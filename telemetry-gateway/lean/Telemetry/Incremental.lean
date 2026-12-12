/-
Incremental, per-connection streaming decoder. See `Telemetry.LEB128` for the
whole-input reference; this module defines the state machine each connection
runs and proves its steps against that reference.

A connection's dialect (`canonical : Bool`) is fixed by its handshake and
never changes for the life of the connection. Feeding bytes one at a time
through `step` is therefore provably the same computation as handing the whole
chunk to `LEB128.decodeLoop`: a version switch observed mid-record on the wire
cannot alter a counter whose decoding has already begun, because the frozen
dialect flag is the only dialect input `step` ever reads, and no transition
rewrites it.
-/

import Telemetry.LEB128

namespace Telemetry.Incremental

open Telemetry.LEB128

/-- A connection is either actively consuming bytes or paused. A paused
connection retains its partial record but refuses new input until resumed. -/
inductive Status where
  | running : Status
  | paused : Status
  deriving DecidableEq, Repr

/-- Per-connection streaming state.

* `canonical` is the handshake-locked dialect (`true` = new/strict,
  `false` = old/lenient);
* `acc` is the running accumulator and `shift` the next group's bit offset,
  mirroring `LEB128.decodeLoop`'s arguments exactly;
* `buffered` is the bytes of the record currently in flight (newest byte at
  the head), at most `maxBytes` of them;
* `status` supports pausing without discarding the half-received record. -/
structure ConnState where
  canonical : Bool
  acc : Nat
  shift : Nat
  buffered : List UInt8
  status : Status
  deriving Repr

/-- A fresh connection starts a record at shift zero with an empty buffer. The
dialect is supplied once, at handshake time and is thereafter immutable. -/
def init (canonical : Bool) : ConnState :=
  ⟨canonical, 0, 0, [], Status.running⟩

/-- Pausing keeps every buffered byte and the accumulator intact. -/
def pause (s : ConnState) : ConnState :=
  { s with status := Status.paused }

/-- Resuming returns to running; the partial record is untouched. -/
def resume (s : ConnState) : ConnState :=
  { s with status := Status.running }

/-- Whether this connection will accept another byte right now. -/
def accepts (s : ConnState) : Bool :=
  match s.status with
  | Status.running => true
  | Status.paused => false

/-- Structural invariant every reachable connection state satisfies: the shift
is exactly seven bits per buffered byte, and no more than `maxBytes` bytes may
be in flight at once. -/
structure Inv (s : ConnState) : Prop where
  hbound : s.buffered.length ≤ maxBytes
  hshift : s.shift = groupBits * s.buffered.length

/-- The outcome of feeding one byte. -/
inductive StepResult where
  /-- The byte extended the current record; more bytes are expected. -/
  | cont : ConnState → StepResult
  /-- The byte terminated a record carrying `value`; the carried state is the
  freshly reset connection, ready for the next record. -/
  | complete : Nat → List UInt8 → ConnState → StepResult
  /-- The byte violated the dialect's rules (overflow, overlong, sixth byte);
  the connection's record is rejected and its state left in place. -/
  | reject : ConnState → StepResult
  /-- The connection is paused and refused the byte. -/
  | refuse : ConnState → StepResult
  deriving Repr

/-- Feed a single byte to a connection. The branch order mirrors
`LEB128.decodeLoop` exactly: a terminator runs the canonical then overflow
guards, while a non-terminator runs the five-byte ceiling guard and otherwise
advances the accumulator and shift. -/
def step (s : ConnState) (b : UInt8) : StepResult :=
  if s.status = Status.paused then
    StepResult.refuse s
  else
    let acc' := s.acc + payload b * 2^s.shift
    if isTerminator b then
      let guard := s.canonical && decide (s.shift > 0) && decide (payload b = 0)
      if guard then StepResult.reject s
      else if acc' > maxUInt32 then StepResult.reject s
      else StepResult.complete acc' [] (init s.canonical)
    else
      if s.shift + groupBits ≥ groupBits * maxBytes then
        StepResult.reject s
      else
        StepResult.cont
          { s with acc := acc', shift := s.shift + groupBits,
                   buffered := b :: s.buffered }

/-- The connection state a `step` leaves behind, whatever the outcome. -/
def stepState : StepResult → ConnState
  | StepResult.cont s' | StepResult.complete _ _ s' |
    StepResult.reject s' | StepResult.refuse s' => s'

/-- The outcome of folding a chunk through the per-byte `step`. -/
inductive FeedOutcome where
  | ok : List Nat → ConnState → FeedOutcome
  | failed : ConnState → FeedOutcome
  | paused : ConnState → FeedOutcome
  deriving Repr

/-- Fold a chunk through the per-byte `step`, collecting completed values in
order. A rejected record aborts with `failed`; a paused connection aborts with
`paused`; otherwise every completed record is reported and the final partial
record stays in the returned state. -/
def feedChunk : ConnState → List UInt8 → FeedOutcome
  | s, [] => FeedOutcome.ok [] s
  | s, b :: rest =>
    match step s b with
    | StepResult.refuse _ => FeedOutcome.paused s
    | StepResult.reject _ => FeedOutcome.failed s
    | StepResult.cont s' =>
      match feedChunk s' rest with
      | FeedOutcome.ok vs s'' => FeedOutcome.ok vs s''
      | other => other
    | StepResult.complete v _ s' =>
      match feedChunk s' rest with
      | FeedOutcome.ok vs s'' => FeedOutcome.ok (v :: vs) s''
      | other => other
termination_by _ bs => bs.length

/-- The connection state a `feedChunk` leaves behind, whatever the outcome. -/
def feedState : FeedOutcome → ConnState
  | FeedOutcome.ok _ s' | FeedOutcome.failed s' | FeedOutcome.paused s' => s'

/-- Definitional equations for a one-byte feed, one per `step` outcome. -/
theorem feed_idem (o : FeedOutcome) :
    (match o with
     | FeedOutcome.ok vs s'' => FeedOutcome.ok vs s''
     | other => other) = o := by
  cases o <;> rfl

theorem feed_idem_state (v : Nat) (o : FeedOutcome) :
    feedState (match o with
      | FeedOutcome.ok vs s'' => FeedOutcome.ok (v :: vs) s''
      | other => other) = feedState o := by
  cases o with
  | ok vs st => simp [feedState]
  | failed st => simp [feedState]
  | paused st => simp [feedState]

theorem feedChunk_refuse (s s0 : ConnState) (b : UInt8) (rest : List UInt8)
    (h : step s b = StepResult.refuse s0) :
    feedChunk s (b :: rest) = FeedOutcome.paused s := by
  rw [feedChunk.eq_2 s b rest, h] <;> rfl

theorem feedChunk_reject (s s0 : ConnState) (b : UInt8) (rest : List UInt8)
    (h : step s b = StepResult.reject s0) :
    feedChunk s (b :: rest) = FeedOutcome.failed s := by
  rw [feedChunk.eq_2 s b rest, h] <;> rfl

theorem feedChunk_cont (s s' : ConnState) (b : UInt8) (rest : List UInt8)
    (h : step s b = StepResult.cont s') :
    feedChunk s (b :: rest) = feedChunk s' rest := by
  rw [feedChunk.eq_2 s b rest, h]
  exact feed_idem (feedChunk s' rest)

theorem feedChunk_complete (s s' : ConnState) (b : UInt8) (rest v : List UInt8)
    (x : Nat) (h : step s b = StepResult.complete x v s') :
    feedState (feedChunk s (b :: rest)) = feedState (feedChunk s' rest) := by
  rw [feedChunk.eq_2 s b rest, h]
  exact feed_idem_state x (feedChunk s' rest)

/-! ### Invariant: buffer bound and shift accounting -/

/-- A freshly opened connection satisfies the invariant with an empty record. -/
theorem init_inv (c : Bool) : Inv (init c) := by
  refine ⟨?_, ?_⟩
  · simp [init, maxBytes] <;> decide
  · simp [init, groupBits]

/-- Pausing changes only the status, so the structural invariant survives. -/
theorem pause_inv (s : ConnState) (h : Inv s) : Inv (pause s) :=
  ⟨h.hbound, h.hshift⟩

/-- Resuming changes only the status, so the structural invariant survives. -/
theorem resume_inv (s : ConnState) (h : Inv s) : Inv (resume s) :=
  ⟨h.hbound, h.hshift⟩

/-- Every reachable state holds at most `maxBytes` in-flight bytes. -/
theorem buffered_bounded (s : ConnState) (h : Inv s) :
    s.buffered.length ≤ maxBytes :=
  h.hbound

/-- One `step` preserves the structural invariant in every branch: refusal and
rejection return the state unchanged, completion resets it via `init`, and an
accepted continuation appends exactly one byte while the shift-35 guard forbids
ever reaching a sixth. -/
theorem step_inv (s : ConnState) (b : UInt8) (h : Inv s) :
    Inv (stepState (step s b)) := by
  unfold step stepState
  by_cases hp : s.status = Status.paused
  · rw [ite_eq_left hp] <;> exact h
  · rw [ite_eq_right hp]
    let acc' := s.acc + payload b * 2^s.shift
    by_cases ht : isTerminator b
    · rw [ite_eq_left ht]
      let guard := s.canonical && decide (s.shift > 0) && decide (payload b = 0)
      by_cases hg : guard
      · rw [ite_eq_left hg] <;> exact h
      · rw [ite_eq_right hg]
        by_cases ho : acc' > maxUInt32
        · rw [ite_eq_left ho] <;> exact h
        · rw [ite_eq_right ho] <;> exact init_inv s.canonical
    · rw [ite_eq_right ht]
      by_cases hceil : s.shift + groupBits ≥ groupBits * maxBytes
      · rw [ite_eq_left hceil] <;> exact h
      · rw [ite_eq_right hceil]
        have hsh : s.shift = groupBits * s.buffered.length := h.hshift
        have hnum : 7 * s.buffered.length + 7 < 35 := by
          have hlt : s.shift + groupBits < groupBits * maxBytes :=
            Nat.lt_of_not_ge hceil
          have heq1 : s.shift + groupBits =
              7 * s.buffered.length + 7 := by
            rw [hsh] <;> simp [groupBits]
          have heq2 : groupBits * maxBytes = 35 := by
            simp [groupBits, maxBytes] <;> decide
          rw [heq1, heq2] at hlt
          exact hlt
        have hn5 : s.buffered.length < 5 := by omega
        refine ⟨?_, ?_⟩
        · -- appending one byte keeps the buffer at most five
          have hb : (b :: s.buffered).length = s.buffered.length + 1 := by
            simp [List.length_cons]
          rw [hb]
          have hmb : maxBytes = 5 := by simp [maxBytes]
          rw [hmb] <;> omega
        · -- the new shift is seven times the new buffer length
          have hnsh : s.shift + groupBits =
              groupBits * (b :: s.buffered).length := by
            rw [List.length_cons, hsh, Nat.mul_succ] <;> rfl
          exact hnsh

/-- Folding a whole chunk preserves the invariant in every outcome. -/
theorem feed_inv (s : ConnState) (chunk : List UInt8) (h : Inv s) :
    Inv (feedState (feedChunk s chunk)) := by
  induction chunk generalizing s with
  | nil => simp [feedChunk, feedState, h]
  | cons b rest ih =>
    have hs := step_inv s b h
    cases hstep : step s b with
    | refuse s0 =>
      rw [feedChunk_refuse s s0 b rest hstep, feedState]
      exact h
    | reject s0 =>
      rw [feedChunk_reject s s0 b rest hstep, feedState]
      exact h
    | cont s' =>
      have hst : stepState (step s b) = s' := by
        rw [hstep] <;> rfl
      have hi : Inv s' := hst ▸ hs
      rw [feedChunk_cont s s' b rest hstep]
      exact ih s' hi
    | complete _ _ s' =>
      have hst : stepState (step s b) = s' := by
        rw [hstep] <;> rfl
      have hi : Inv s' := hst ▸ hs
      rw [feedChunk_complete s s' b rest _ _ hstep]
      exact ih s' hi

/-! ### The dialect is frozen at the handshake -/

/-- No single `step` ever rewrites the dialect flag. -/
theorem step_canonical (s : ConnState) (b : UInt8) :
    (stepState (step s b)).canonical = s.canonical := by
  unfold step stepState
  by_cases hp : s.status = Status.paused
  · rw [ite_eq_left hp] <;> rfl
  · rw [ite_eq_right hp]
    let acc' := s.acc + payload b * 2^s.shift
    by_cases ht : isTerminator b
    · rw [ite_eq_left ht]
      let guard := s.canonical && decide (s.shift > 0) && decide (payload b = 0)
      by_cases hg : guard
      · rw [ite_eq_left hg] <;> rfl
      · rw [ite_eq_right hg]
        by_cases ho : acc' > maxUInt32
        · rw [ite_eq_left ho] <;> rfl
        · rw [ite_eq_right ho] <;> simp [init]
    · rw [ite_eq_right ht]
      by_cases hceil : s.shift + groupBits ≥ groupBits * maxBytes
      · rw [ite_eq_left hceil] <;> rfl
      · rw [ite_eq_right hceil] <;> rfl

/-- Pause and resume leave the dialect untouched. -/
theorem pause_resume_canonical (s : ConnState) :
    (pause s).canonical = s.canonical ∧ (resume s).canonical = s.canonical := by
  simp [pause, resume]

/-- Folding a whole chunk leaves the dialect identical to the starting one. An
ambient version switch has no representation in any state transition, so a
half-received counter keeps the meaning the handshake assigned it. -/
theorem feed_canonical (s : ConnState) (chunk : List UInt8) :
    (feedState (feedChunk s chunk)).canonical = s.canonical := by
  induction chunk generalizing s with
  | nil => simp [feedChunk, feedState]
  | cons b rest ih =>
    have hc := step_canonical s b
    cases hstep : step s b with
    | refuse s0 =>
      rw [feedChunk_refuse s s0 b rest hstep, feedState]
    | reject s0 =>
      rw [feedChunk_reject s s0 b rest hstep, feedState]
    | cont s' =>
      have hst : stepState (step s b) = s' := by rw [hstep] <;> rfl
      have hcan : s'.canonical = s.canonical := hst ▸ hc
      rw [feedChunk_cont s s' b rest hstep]
      have hih := ih s'
      rw [hcan] at hih
      exact hih
    | complete _ _ s' =>
      have hst : stepState (step s b) = s' := by rw [hstep] <;> rfl
      have hcan : s'.canonical = s.canonical := hst ▸ hc
      rw [feedChunk_complete s s' b rest _ _ hstep]
      have hih := ih s'
      rw [hcan] at hih
      exact hih

/-! ### One incremental step is one reference unfold -/

/-- Feeding byte `b` to a running connection performs exactly the transition the
reference `decodeLoop` makes on `b :: rest` at the same accumulator and shift.
A continuation state exposes the reference's next `(acc, shift)`; a completion
coincides with its successful return; a rejection coincides with `none`. -/
theorem step_matches_loop (s : ConnState) (b : UInt8) (rest : List UInt8)
    (hrun : s.status = Status.running) :
    match step s b with
    | StepResult.cont s' =>
        decodeLoop s.canonical s.acc s.shift (b :: rest) =
          decodeLoop s.canonical s'.acc s'.shift rest
    | StepResult.complete v _ _ =>
        decodeLoop s.canonical s.acc s.shift (b :: rest) =
          some ⟨v, rest⟩
    | StepResult.reject _ =>
        decodeLoop s.canonical s.acc s.shift (b :: rest) = none
    | StepResult.refuse _ => True := by
  unfold step
  have hnp : ¬(s.status = Status.paused) := by
    intro h; rw [h] at hrun <;> simp at hrun
  rw [ite_eq_right hnp]
  let acc' := s.acc + payload b * 2^s.shift
  let guard := s.canonical && decide (s.shift > 0) && decide (payload b = 0)
  by_cases ht : isTerminator b
  · -- terminating byte: run the canonical guard, then the overflow guard
    rw [ite_eq_left ht]
    by_cases hg : guard
    · rw [ite_eq_left hg]
      simp only [decodeLoop]
      rw [ite_eq_left ht, ite_eq_left hg]
    · rw [ite_eq_right hg]
      by_cases ho : acc' > maxUInt32
      · rw [ite_eq_left ho]
        simp only [decodeLoop]
        rw [ite_eq_left ht, ite_eq_right hg, ite_eq_left ho]
      · rw [ite_eq_right ho]
        simp only [decodeLoop]
        rw [ite_eq_left ht, ite_eq_right hg, ite_eq_right ho]
  · -- continuation byte: the five-byte ceiling guard, then recurse
    rw [ite_eq_right ht]
    by_cases hceil : s.shift + groupBits ≥ groupBits * maxBytes
    · rw [ite_eq_left hceil]
      simp only [decodeLoop]
      rw [ite_eq_right ht, ite_eq_left hceil]
    · rw [ite_eq_right hceil]
      simp only [decodeLoop]
      rw [ite_eq_right ht, ite_eq_right hceil]

/-- A running connection that continues exposes the reference's next state. -/
theorem step_cont_loop (s s' : ConnState) (b : UInt8) (rest : List UInt8)
    (hrun : s.status = Status.running)
    (hstep : step s b = StepResult.cont s') :
    decodeLoop s.canonical s.acc s.shift (b :: rest) =
      decodeLoop s.canonical s'.acc s'.shift rest := by
  have := step_matches_loop s b rest hrun
  rw [hstep] at this
  exact this

/-- A running connection's completion state is always the freshly reset
`init s.canonical`, by definition of `step`. -/
theorem step_complete_state (s : ConnState) (b : UInt8)
    (hrun : s.status = Status.running)
    (w : Nat) (t : List UInt8) (s' : ConnState)
    (hstep : step s b = StepResult.complete w t s') :
    s' = init s.canonical := by
  have hnp : ¬(s.status = Status.paused) := by
    intro hp; rw [hp] at hrun <;> simp at hrun
  -- a completion can only arise on a terminating byte with both guards clear;
  -- every other branch builds reject/cont, which cannot equal complete
  have ht : isTerminator b = true := by
    unfold step at hstep
    rw [ite_eq_right hnp] at hstep
    by_cases h : isTerminator b
    · exact h
    · rw [ite_eq_right h] at hstep
      by_cases hc : s.shift + groupBits ≥ groupBits * maxBytes
      · rw [ite_eq_left hc] at hstep <;> simp at hstep
      · rw [ite_eq_right hc] at hstep <;> simp at hstep
  let g := s.canonical && decide (s.shift > 0) && decide (payload b = 0)
  let acc' := s.acc + payload b * 2^s.shift
  have hg : g = false := by
    cases h : g with
    | true =>
      unfold step at hstep
      rw [ite_eq_right hnp, ite_eq_left ht, ite_eq_left h] at hstep
      simp at hstep
    | false => rfl
  have ho : ¬(acc' > maxUInt32) := by
    by_cases h : acc' > maxUInt32
    · unfold step at hstep
      rw [ite_eq_right hnp, ite_eq_left ht] at hstep
      rw [ite_eq_left h] at hstep
      simp at hstep
    · exact h
  unfold step at hstep
  rw [ite_eq_right hnp, ite_eq_left ht] at hstep
  dsimp only at hstep
  have hgl :
      (s.canonical && decide (s.shift > 0) && decide (payload b = 0)) = false := hg
  simp only [hgl] at hstep
  rw [ite_eq_right ho] at hstep
  injection hstep with _ _ hz
  exact hz.symm

/-- A running connection that completes matches a successful reference return. -/
theorem step_complete_loop (s : ConnState) (b : UInt8) (rest : List UInt8)
    (w : Nat) (t : List UInt8) (s' : ConnState)
    (hrun : s.status = Status.running)
    (hstep : step s b = StepResult.complete w t s') :
    decodeLoop s.canonical s.acc s.shift (b :: rest) = some ⟨w, rest⟩ ∧
      s' = init s.canonical := by
  have hmain := step_matches_loop s b rest hrun
  have hdec : decodeLoop s.canonical s.acc s.shift (b :: rest) =
      some ⟨w, rest⟩ := by
    rw [hstep] at hmain
    exact hmain
  have hz : s' = init s.canonical := step_complete_state s b hrun w t s' hstep
  exact ⟨hdec, hz⟩

/-- A running connection that rejects matches the reference returning `none`. -/
theorem step_reject_loop (s s0 : ConnState) (b : UInt8) (rest : List UInt8)
    (hrun : s.status = Status.running)
    (hstep : step s b = StepResult.reject s0) :
    decodeLoop s.canonical s.acc s.shift (b :: rest) = none := by
  have := step_matches_loop s b rest hrun
  rw [hstep] at this
  exact this

/-- An accepted continuation preserves the running status. -/
theorem step_cont_status (s s' : ConnState) (b : UInt8)
    (hrun : s.status = Status.running)
    (hstep : step s b = StepResult.cont s') :
    s'.status = Status.running := by
  have hnp : ¬(s.status = Status.paused) := by
    intro hp; rw [hp] at hrun <;> simp at hrun
  have hnt : ¬isTerminator b := by
    intro ht
    unfold step at hstep
    rw [ite_eq_right hnp, ite_eq_left ht] at hstep
    by_cases hg : s.canonical && decide (s.shift > 0) && decide (payload b = 0)
    · rw [ite_eq_left hg] at hstep <;> simp at hstep
    · rw [ite_eq_right hg] at hstep
      by_cases ho : s.acc + payload b * 2^s.shift > maxUInt32
      · rw [ite_eq_left ho] at hstep <;> simp at hstep
      · rw [ite_eq_right ho] at hstep <;> simp at hstep
  unfold step at hstep
  rw [ite_eq_right hnp, ite_eq_right hnt] at hstep
  have hceil : ¬(s.shift + groupBits ≥ groupBits * maxBytes) := by
    intro hc
    rw [ite_eq_left hc] at hstep <;> simp at hstep
  rw [ite_eq_right hceil] at hstep
  injection hstep with hz
  let contState : ConnState :=
    { canonical := s.canonical,
      acc := s.acc + payload b * 2^s.shift,
      shift := s.shift + groupBits,
      buffered := b :: s.buffered,
      status := s.status }
  have hseq : s' = contState := hz.symm
  rw [hseq]
  have : contState.status = s.status := by
    simp [contState]
  rw [this, hrun] <;> rfl

/-- A running connection can never produce a refusal. -/
theorem step_no_refuse (s s0 : ConnState) (b : UInt8)
    (hrun : s.status = Status.running) :
    step s b ≠ StepResult.refuse s0 := by
  have hnp : ¬(s.status = Status.paused) := by
    intro hp; rw [hp] at hrun <;> simp at hrun
  intro heq
  unfold step at heq
  rw [ite_eq_right hnp] at heq
  by_cases ht : isTerminator b
  · rw [ite_eq_left ht] at heq
    by_cases hg : s.canonical && decide (s.shift > 0) && decide (payload b = 0)
    · rw [ite_eq_left hg] at heq <;> simp at heq
    · rw [ite_eq_right hg] at heq
      by_cases ho : s.acc + payload b * 2^s.shift > maxUInt32
      · rw [ite_eq_left ho] at heq <;> simp at heq
      · rw [ite_eq_right ho] at heq <;> simp at heq
  · rw [ite_eq_right ht] at heq
    by_cases hc : s.shift + groupBits ≥ groupBits * maxBytes
    · rw [ite_eq_left hc] at heq <;> simp at heq
    · rw [ite_eq_right hc] at heq <;> simp at heq

/-! ### A whole record fed incrementally equals the whole-input decode -/

/-- Core simulation: whenever the reference engine successfully consumes an
entire record (empty tail) starting from `(acc, shift)`, folding those same
bytes through the state machine from a matching running state emits exactly
that value and leaves the connection freshly reset. -/
theorem feed_loop_equiv :
    ∀ (c : Bool) (bs : List UInt8),
      ∀ (acc shift : Nat) (v : Nat),
        decodeLoop c acc shift bs = some ⟨v, []⟩ →
        ∀ (s : ConnState), s.status = Status.running → s.canonical = c →
          s.acc = acc → s.shift = shift → Inv s →
          feedChunk s bs = FeedOutcome.ok [v] (init c) := by
  intro c bs
  induction bs with
  | nil =>
    intro acc shift v h s _ _ _ _ _
    simp [decodeLoop] at h
  | cons b rest ih =>
    intro acc shift v h s hrun hc hacc hshift hinv
    cases hstep : step s b with
    | refuse s0 =>
      exact False.elim (step_no_refuse s s0 b hrun hstep)
    | reject s0 =>
      have hnone : decodeLoop s.canonical s.acc s.shift (b :: rest) = none :=
        step_reject_loop s s0 b rest hrun hstep
      rw [hc, hacc, hshift] at hnone
      rw [hnone] at h
      simp at h
    | complete w t s' =>
      have ⟨hdec, hinit⟩ := step_complete_loop s b rest w t s' hrun hstep
      rw [hc, hacc, hshift] at hdec
      rw [hdec] at h
      have hinj : (⟨w, rest⟩ : Decoded) = ⟨v, []⟩ := by simpa using h
      have hrest : rest = [] := congrArg Decoded.rest hinj
      have hv : w = v := congrArg Decoded.value hinj
      have hs' : s' = init c := by rw [hinit, hc]
      rw [hrest] at *
      rw [feedChunk.eq_2 s b []]
      simp only [hstep]
      rw [feedChunk.eq_1 s', hs', hv]
    | cont s' =>
      have hdec : decodeLoop s.canonical s.acc s.shift (b :: rest) =
          decodeLoop s.canonical s'.acc s'.shift rest :=
        step_cont_loop s s' b rest hrun hstep
      rw [hc, hacc, hshift] at hdec
      rw [hdec] at h
      have hst : stepState (step s b) = s' := by rw [hstep] <;> rfl
      have hinv' : Inv s' := by
        rw [← hst]; exact step_inv s b hinv
      have hcan : s'.canonical = c := by
        rw [← hst]; exact (step_canonical s b) ▸ hc
      have hrun' : s'.status = Status.running :=
        step_cont_status s s' b hrun hstep
      rw [feedChunk_cont s s' b rest hstep]
      exact ih s'.acc s'.shift v h s' hrun' hcan rfl rfl hinv'

/-- Top-level whole-record equivalence: feeding the exact bytes of a record
that the whole-input reference decodes with an empty tail produces the single
value `v` and resets the connection. Because `feedChunk` is a byte-wise fold,
the result is independent of how the bytes are split into chunks on the way
in; only their ordered concatenation matters. -/
theorem feed_record (c : Bool) (bs : List UInt8) (v : Nat)
    (h : decode c bs = some ⟨v, []⟩) :
    feedChunk (init c) bs = FeedOutcome.ok [v] (init c) :=
  feed_loop_equiv c bs 0 0 v h (init c) rfl rfl rfl rfl (init_inv c)

end Telemetry.Incremental
