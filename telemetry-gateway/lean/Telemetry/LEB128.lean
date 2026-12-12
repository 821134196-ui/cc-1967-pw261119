/-
Telemetry gateway — LEB128 (UInt32, little-endian, 7-bit groups, LSB-first).

Two on-wire dialects share one framing:

* the strict (new) gateway accepts only the shortest, canonical encoding: no
  redundant zero high groups, and a fifth byte only when it carries value
  bits;
* the lenient (old) gateway tolerates empty high groups, but never crosses
  five bytes and never accepts a value exceeding 32 bits.

This module gives the whole-input reference definitions over `List UInt8`.
`Telemetry.Incremental` defines the per-connection streaming state machine and
proves its steps against these references.
-/

namespace Telemetry.LEB128

/-- Largest value that fits in 32 bits. -/
def maxUInt32 : Nat := 2^32 - 1

/-- Payload bits per wire byte. -/
def groupBits : Nat := 7

/-- Maximum number of wire bytes for a UInt32 LEB128 value. -/
def maxBytes : Nat := 5

/-- Continuation bit: set on every byte except the terminating one. -/
def contBit (b : UInt8) : Bool := b &&& 0x80 != 0

/-- The seven payload bits of a wire byte. -/
def payload (b : UInt8) : Nat := (b &&& 0x7f).toNat

/-- A byte terminates a record when its continuation bit is clear. -/
def isTerminator (b : UInt8) : Bool := !contBit b

/-- Result of a reference decode: value plus untouched remainder. -/
structure Decoded where
  value : Nat
  rest  : List UInt8
  deriving Repr

/--
Shared recursive reference engine.

* `acc`       — value accumulated from groups already consumed
* `shift`     — bit position of the current group (0, 7, 14, 21, 28)
* `canonical` — strict dialect when `true` (reject redundant zero high
  groups); lenient when `false` (accept them, still enforce the five-byte
  ceiling and the 32-bit value ceiling).
-/
def decodeLoop (canonical : Bool) :
    (acc shift : Nat) → (bs : List UInt8) → Option Decoded
  | _, _, [] => none
  | acc, shift, b :: rest =>
      let acc' := acc + payload b * 2^shift
      if isTerminator b then
        if canonical && shift > 0 && payload b = 0 then none
        else if acc' > maxUInt32 then none
        else some ⟨acc', rest⟩
      else
        let shift' := shift + groupBits
        if shift' ≥ groupBits * maxBytes then none
        else decodeLoop canonical acc' shift' rest

/-- Strict (new-version) reference decode: shortest encoding only. -/
def decodeStrict (bs : List UInt8) : Option Decoded :=
  decodeLoop true 0 0 bs

/-- Lenient (old-version) reference decode: empty high groups tolerated. -/
def decodeLenient (bs : List UInt8) : Option Decoded :=
  decodeLoop false 0 0 bs

/-- Dialect-selecting reference decode. -/
def decode (canonical : Bool) : List UInt8 → Option Decoded :=
  decodeLoop canonical 0 0

/-! ### Canonical encoding -/

/-- Recursive canonical encoding; never called with `0`. -/
def encodeGo (n : Nat) : List UInt8 :=
  if h : n = 0 then []
  else
    let low := n % 128
    let high := n / 128
    let b : UInt8 := low.toUInt8 ||| (if high = 0 then 0 else 0x80)
    b :: encodeGo high
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- One-step unfolding of `encodeGo` at a positive input. -/
theorem encodeGo_eq (v : Nat) (hv : 0 < v) :
    encodeGo v =
      ((v % 128).toUInt8 |||
        (if v / 128 = 0 then (0 : UInt8) else 0x80)) ::
      encodeGo (v / 128) := by
  have hne : v ≠ 0 := Nat.ne_of_gt hv
  rw [encodeGo.eq_1 v]
  exact dite_eq_right hne

/-- Encode an in-range value. Zero is the single byte `0x00`. -/
def encode (v : Nat) (_h : v ≤ maxUInt32) : List UInt8 :=
  if v = 0 then [0] else encodeGo v

/- Small arithmetic facts -/

theorem payload_lt128 (b : UInt8) : payload b < 128 :=
  Nat.and_lt_two_pow b.toNat (by decide : (127 : Nat) < 2^7)

/-- A number below 128 has its bit 7 clear: `n &&& 128 = 0`. -/
theorem nat_and_128_eq_zero (n : Nat) (h : n < 128) : n &&& 128 = 0 := by
  have hc : 128 &&& (2^7 - 1) = 0 := by decide
  have h2 : (n &&& 128) &&& (2^7 - 1) = 0 := by
    rw [Nat.and_assoc, hc] <;> simp
  have h3 : n &&& 128 ≤ n := Nat.and_le_left
  have h4 : n &&& 128 < 128 := by omega
  have h5 : (n &&& 128) % 128 = 0 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod (n &&& 128) 7]
    exact h2
  omega

/-- `payload` of a byte built from a number below 128 is that number. -/
theorem payload_of_lt128 (n : Nat) (h : n < 128) :
    payload (n.toUInt8 ||| (0 : UInt8)) = n := by
  have h8 : n < 256 := Nat.lt_trans h (by decide)
  have hto : n.toUInt8.toNat = n := UInt8.toNat_ofNat_of_lt h8
  have hsimp : ((n.toUInt8 ||| (0 : UInt8)) &&& 0x7f).toNat = n &&& 127 := by
    have h0 : UInt8.toNat (0 : UInt8) = 0 := by simp
    have h127 : UInt8.toNat (0x7f : UInt8) = 127 := by
      simp [UInt8.toNat_ofNat_of_lt (by decide : (127 : Nat) < 256)]
    simp only [UInt8.toNat_and, UInt8.toNat_or, hto, h0, h127]
    <;> simp
  rw [payload, hsimp]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) h

/-- Continuation status of an `encodeGo` head byte. -/
theorem encodeGo_head_cont (v : Nat) (_hv : 0 < v) :
    contBit ((v % 128).toUInt8 ||| (if v / 128 = 0 then (0 : UInt8) else 0x80)) =
      (v / 128 ≠ 0) := by
  let low := v % 128
  let b0 : UInt8 := low.toUInt8 ||| (if v / 128 = 0 then (0 : UInt8) else 0x80)
  have hlt : low < 128 := Nat.mod_lt v (by decide)
  have h8 : low < 256 := Nat.lt_trans hlt (by decide)
  have hto : low.toUInt8.toNat = low := UInt8.toNat_ofNat_of_lt h8
  have h0 : low &&& 128 = 0 := nat_and_128_eq_zero low hlt
  have h128 : UInt8.toNat (0x80 : UInt8) = 128 := by
    simp [UInt8.toNat_ofNat_of_lt (by decide : (128 : Nat) < 256)]
  show contBit b0 = (v / 128 ≠ 0)
  by_cases h : v / 128 = 0
  · -- high part empty: byte is just the low group; since low < 128 its bit 7
    -- is clear, so the continuation bit is false
    have he : b0 = low.toUInt8 := by
      simp [b0, h]
    rw [he]
    have hband : (low.toUInt8 &&& 0x80).toNat = 0 := by
      have h128 : UInt8.toNat (0x80 : UInt8) = 128 := by
        simp [UInt8.toNat_ofNat_of_lt (by decide : (128 : Nat) < 256)]
      simp only [UInt8.toNat_and, hto, h128, h0]
    have heq : (low.toUInt8 &&& 0x80) = (0 : UInt8) :=
      UInt8.toNat_inj.1 hband
    rw [contBit, heq] <;> simp [h]
  · -- high part present: byte is low group OR 0x80, continuation bit set
    have he : b0 = low.toUInt8 ||| (0x80 : UInt8) := by
      simp [b0, h]
    rw [he]
    have hband : ((low.toUInt8 ||| (0x80 : UInt8)) &&& 0x80).toNat = 128 := by
      have h128 : UInt8.toNat (0x80 : UInt8) = 128 := by
        simp [UInt8.toNat_ofNat_of_lt (by decide : (128 : Nat) < 256)]
      simp only [UInt8.toNat_and, UInt8.toNat_or, hto, h128]
      rw [Nat.and_or_distrib_right, h0] <;> simp
    have hne : (low.toUInt8 ||| (0x80 : UInt8)) &&& 0x80 ≠ (0 : UInt8) := by
      intro eq
      rw [eq] at hband
      simp at hband
    have hc : contBit (low.toUInt8 ||| (0x80 : UInt8)) = true := by
      rw [contBit]
      simp [hne]
    rw [hc]
    have hne2 : v / 128 ≠ 0 := h
    simp [hne2]

/-- The seven-bit payload of an `encodeGo` head byte is exactly `v % 128`. -/
theorem encodeGo_head_payload (v : Nat) (_hv : 0 < v) :
    payload ((v % 128).toUInt8 |||
        (if v / 128 = 0 then (0 : UInt8) else 0x80)) = v % 128 := by
  have hlt : v % 128 < 128 := Nat.mod_lt v (by decide)
  have h8 : v % 128 < 256 := Nat.lt_trans hlt (by decide)
  have hto : (v % 128).toUInt8.toNat = v % 128 := UInt8.toNat_ofNat_of_lt h8
  have h127 : UInt8.toNat (0x7f : UInt8) = 127 := by
    simp [UInt8.toNat_ofNat_of_lt (by decide : (127 : Nat) < 256)]
  by_cases h : v / 128 = 0
  · rw [ite_eq_left h]
    have hz : UInt8.toNat (0 : UInt8) = 0 := by simp
    have hsimp : (((v % 128).toUInt8 ||| (0 : UInt8)) &&& 0x7f).toNat =
        (v % 128) &&& 127 := by
      simp only [UInt8.toNat_and, UInt8.toNat_or, hto, h127, hz] <;> simp
    rw [payload, hsimp]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) hlt
  · rw [ite_eq_right h]
    have h128 : UInt8.toNat (0x80 : UInt8) = 128 := by
      simp [UInt8.toNat_ofNat_of_lt (by decide : (128 : Nat) < 256)]
    have hsimp : (((v % 128).toUInt8 ||| (0x80 : UInt8)) &&& 0x7f).toNat =
        ((v % 128) ||| 128) &&& 127 := by
      simp only [UInt8.toNat_and, UInt8.toNat_or, hto, h128, h127] <;> simp
    rw [payload, hsimp, Nat.and_or_distrib_right]
    have h0 : (v % 128) &&& 127 = v % 128 :=
      Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) hlt
    rw [h0]
    have h1 : 128 &&& 127 = 0 := by decide
    rw [h1] <;> simp

/-
### Successful decodes preserve the unconsumed tail

At every loop entry the working list is the original list with a prefix
dropped. On success the returned `rest` is therefore exactly the original
input minus the consumed record prefix.
-/

/-- Generalised tail preservation: any success at `bs = drop k orig` returns
`drop j orig` for some `j ≥ k`. -/
theorem loop_preserves_tail (canonical : Bool) :
    ∀ (acc shift k : Nat) (orig bs : List UInt8),
      bs = List.drop k orig →
      ∀ d, decodeLoop canonical acc shift bs = some d →
        ∃ j, j ≥ k ∧ d.rest = List.drop j orig := by
  intro acc shift k orig bs hbs d h
  induction bs generalizing acc shift k orig with
  | nil => simp [decodeLoop] at h
  | cons b bs ih =>
    simp only [decodeLoop] at h
    by_cases ht : isTerminator b
    · rw [ite_eq_left ht] at h
      by_cases hc : canonical && decide (shift > 0) && decide (payload b = 0)
      · rw [ite_eq_left hc] at h; contradiction
      · rw [ite_eq_right hc] at h
        by_cases ho : acc + payload b * 2^shift > maxUInt32
        · rw [ite_eq_left ho] at h; contradiction
        · rw [ite_eq_right ho] at h
          have hraw : ⟨acc + payload b * 2^shift, bs⟩ = d := by
            simpa [Option.some_inj] using h
          have hdeq : d = ⟨acc + payload b * 2^shift, bs⟩ := hraw.symm
          refine ⟨k+1, Nat.le_succ k, ?_⟩
          rw [hdeq]
          show bs = List.drop (k+1) orig
          have hstep : List.drop 1 (b :: bs) = List.drop 1 (List.drop k orig) := by
            rw [hbs]
          simpa [List.drop_succ_cons] using hstep
    · rw [ite_eq_right ht] at h
      by_cases hg : shift + groupBits ≥ groupBits * maxBytes
      · rw [ite_eq_left hg] at h; contradiction
      · rw [ite_eq_right hg] at h
        have hdrop : bs = List.drop (k+1) orig := by
          have := congrArg (fun (l : List UInt8) => List.drop 1 l) hbs
          simpa [List.drop_succ_cons] using this
        have ⟨j, hj1, hj2⟩ :=
          ih (acc + payload b * 2^shift) (shift + groupBits) (k+1) orig
            hdrop h
        refine ⟨j, Nat.le_trans (Nat.le_succ k) hj1, hj2⟩

/-- Both dialects preserve the unconsumed tail on successful decode, and the
consumed prefix together with the tail reconstructs the original input. -/
theorem decode_preserves_tail (canonical : Bool) (orig : List UInt8)
    (d : Decoded) (h : decode canonical orig = some d) :
    ∃ k, d.rest = List.drop k orig ∧
      List.take k orig ++ d.rest = orig := by
  have ⟨k, _, hrest⟩ :=
    loop_preserves_tail canonical 0 0 0 orig orig rfl d h
  refine ⟨k, hrest, ?_⟩
  rw [hrest, List.take_append_drop]

/-
### `encode` round-trips through the strict decoder

The central inductive argument: feeding `encodeGo v` into the strict engine
with accumulated value `acc` and shift `shift` succeeds with `acc + v * 2^shift`
and an empty tail, provided the running value stays within `maxUInt32`.
-/

/-- Generalised strict round-trip over the recursive encoding. -/
theorem strict_loop_encodeGo :
    ∀ (v : Nat), ∀ (acc shift : Nat), 0 < v →
      acc + v * 2^shift ≤ maxUInt32 →
      decodeLoop true acc shift (encodeGo v) =
        some ⟨acc + v * 2^shift, []⟩ := by
  intro v
  induction v using WellFounded.induction Nat.lt_wfRel.wf with
  | h v ih =>
    intro acc shift hv hbound
    let low : Nat := v % 128
    let high : Nat := v / 128
    let b : UInt8 :=
      low.toUInt8 ||| (if high = 0 then (0 : UInt8) else 0x80)
    have hlow : low < 128 := Nat.mod_lt v (by decide)
    have hdiv : v = low + 128 * high := (Nat.mod_add_div v 128).symm
    have henc : encodeGo v = b :: encodeGo high := encodeGo_eq v hv
    have hpb : payload b = low := encodeGo_head_payload v hv
    have hcont : contBit b = (high ≠ 0) := encodeGo_head_cont v hv
    rw [henc]
    simp only [decodeLoop]
    by_cases hh : high = 0
    · -- terminating group: high = 0, so v = low and the byte ends the record
      have hne : (high ≠ 0) = false := by simp [hh]
      have h2 : (contBit b = true) = false := Eq.trans hcont hne
      have hcb : contBit b = false := by
        cases hx : contBit b with
        | true => simp [hx] at h2
        | false => rfl
      have hterm : isTerminator b := by
        simp [isTerminator, hcb]
      rw [ite_eq_left hterm]
      have hlowv : low = v := by omega
      have hcanon :
          ¬(true && decide (shift > 0) && decide (payload b = 0)) := by
        rw [hpb, hlowv]
        simp [Nat.ne_of_gt hv]
      rw [ite_eq_right hcanon]
      have hnooverflow : ¬(acc + payload b * 2^shift > maxUInt32) := by
        rw [hpb, hlowv]
        exact Nat.not_lt.mpr hbound
      rw [ite_eq_right hnooverflow]
      have htail : encodeGo high = [] := by
        have h0 : high = 0 := hh
        rw [h0, encodeGo.eq_1 0]
        exact dite_eq_left rfl
      have hgoal :
          (some ⟨acc + payload b * 2^shift, encodeGo high⟩ : Option Decoded) =
            some ⟨acc + v * 2^shift, []⟩ := by
        rw [htail, hpb, hlowv] <;> rfl
      exact hgoal
    · -- continuation group: peel one group and recurse on high
      have hne : (high ≠ 0) = true := by simp [hh]
      have h2 : (contBit b = true) = true := Eq.trans hcont hne
      have hcb : contBit b = true := by
        cases hx : contBit b with
        | true => rfl
        | false => simp [hx] at h2
      have hnt : ¬isTerminator b := by
        simp [isTerminator, hcb]
      rw [ite_eq_right hnt]
      have hguard : shift + groupBits < groupBits * maxBytes := by
        have hlt35 : shift + 7 < 35 := by
          have hdec : Decidable (shift < 28) := inferInstance
          cases hdec with
          | isTrue hlt => omega
          | isFalse hge =>
            have hs : shift ≥ 28 := by omega
            have hv128 : v ≥ 128 :=
              Nat.le_of_not_lt (fun hlt2 => hh (Nat.div_eq_of_lt hlt2))
            have hp : 2^shift ≥ 2^28 :=
              Nat.pow_le_pow_of_le (by decide) hs
            have h1 : v * 2^shift ≥ 2^35 := by
              have : v * 2^shift ≥ 128 * 2^28 := Nat.mul_le_mul hv128 hp
              have h35 : 128 * 2^28 = 2^35 := by decide
              rw [h35] at this
              exact this
            have hle : 2^35 ≤ acc + v * 2^shift := by
              rw [Nat.add_comm]
              exact Nat.le_trans h1 (Nat.le_add_right (v * 2^shift) acc)
            have h4 : 2^35 > maxUInt32 := by decide
            have h2 : maxUInt32 < acc + v * 2^shift :=
              Nat.lt_of_lt_of_le h4 hle
            exact False.elim
              (Nat.lt_irrefl (acc + v * 2^shift)
                (Nat.lt_of_le_of_lt hbound h2))
        have hnum : shift + groupBits = shift + 7 := by rfl
        have hden : groupBits * maxBytes = 35 := by decide
        rw [hnum, hden]
        exact hlt35
      have hneg : ¬(shift + groupBits ≥ groupBits * maxBytes) := by
        omega
      rw [ite_eq_right hneg]
      have hhigh_lt : high < v := Nat.div_lt_self hv (by decide)
      have hhigh_pos : 0 < high := Nat.pos_of_ne_zero hh
      have hbound2 :
          (acc + low * 2^shift) + high * 2^(shift + groupBits) ≤ maxUInt32 := by
        have hpow : 2^(shift + groupBits) = 128 * 2^shift := by
          rw [Nat.pow_add, Nat.mul_comm] <;> rfl
        calc
          (acc + low * 2^shift) + high * 2^(shift + groupBits)
            = (acc + low * 2^shift) + high * (128 * 2^shift) := by rw [hpow]
          _ = (acc + low * 2^shift) + (128 * high) * 2^shift := by
            have hrearr : high * (128 * 2^shift) = (128 * high) * 2^shift := by
              calc high * (128 * 2^shift)
                  = (high * 128) * 2^shift := by rw [Nat.mul_assoc]
                _ = (128 * high) * 2^shift := by rw [Nat.mul_comm high 128]
            rw [hrearr]
          _ = acc + (low + 128 * high) * 2^shift := by
            rw [Nat.add_assoc, ← Nat.add_mul]
          _ = acc + v * 2^shift := by
            have : low + 128 * high = v := hdiv.symm
            rw [this]
          _ ≤ maxUInt32 := hbound
      have hih := ih high hhigh_lt (acc + low * 2^shift) (shift + groupBits)
        hhigh_pos hbound2
      have hpow : 2^(shift + groupBits) = 128 * 2^shift := by
        rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      have hval :
          (acc + low * 2^shift) + high * 2^(shift + groupBits) =
            acc + v * 2^shift := by
        calc
          (acc + low * 2^shift) + high * 2^(shift + groupBits)
            = (acc + low * 2^shift) + high * (128 * 2^shift) := by rw [hpow]
          _ = (acc + low * 2^shift) + (128 * high) * 2^shift := by
            have hrearr : high * (128 * 2^shift) = (128 * high) * 2^shift := by
              calc high * (128 * 2^shift)
                  = (high * 128) * 2^shift := by rw [Nat.mul_assoc]
                _ = (128 * high) * 2^shift := by rw [Nat.mul_comm high 128]
            rw [hrearr]
          _ = acc + (low + 128 * high) * 2^shift := by
            rw [Nat.add_assoc, ← Nat.add_mul]
          _ = acc + v * 2^shift := by
            have : low + 128 * high = v := hdiv.symm
            rw [this]
      rw [hpb]
      rw [hval] at hih
      exact hih

/-- Strict decode of `encode v h` yields `v` with an empty tail. -/
theorem strict_roundtrip (v : Nat) (hv : v ≤ maxUInt32) :
    decodeStrict (encode v hv) = some ⟨v, []⟩ := by
  by_cases hz : v = 0
  · subst hz
    simp [encode, decodeStrict, decodeLoop, isTerminator, contBit, payload]
    <;> decide
  · have hpos : 0 < v := Nat.pos_of_ne_zero hz
    have henc : encode v hv = encodeGo v := by
      simp [encode, hz]
    rw [henc, decodeStrict]
    have hmain := strict_loop_encodeGo v 0 0 hpos (by simpa using hv)
    simpa using hmain

/-
### Boundary rejection: five-byte ceiling and 32-bit value ceiling

Both dialects must reject a record that would consume a sixth byte, and a
five-byte record whose fifth group pushes the value past `maxUInt32`.
-/

/-- One accepted continuation step: the guard is clear, so the engine
advances the accumulator and the shift. -/
theorem step_cont (c : Bool) (acc shift : Nat) (b : UInt8) (rest)
    (hc : contBit b = true)
    (hg : ¬(shift + groupBits ≥ groupBits * maxBytes)) :
    decodeLoop c acc shift (b :: rest) =
      decodeLoop c (acc + payload b * 2^shift) (shift + groupBits) rest := by
  simp only [decodeLoop]
  have hnt : ¬isTerminator b := by simp [isTerminator, hc]
  rw [ite_eq_right hnt, ite_eq_right hg]

/-- At shift 28 a continuation byte is always rejected: its successor shift
35 reaches the five-byte ceiling. -/
theorem guard_at_28 (c : Bool) (acc : Nat) (b : UInt8) (rest)
    (hc : contBit b = true) :
    decodeLoop c acc 28 (b :: rest) = none := by
  simp only [decodeLoop]
  have hnt : ¬isTerminator b := by simp [isTerminator, hc]
  rw [ite_eq_right hnt]
  have hg : 28 + groupBits ≥ groupBits * maxBytes := by decide
  rw [ite_eq_left hg]

/-- Five continuation bytes in a row are rejected by either dialect: the
fifth one hits the shift-35 guard before any terminator can arrive. -/
theorem reject_five_continuations (c : Bool)
    (b0 b1 b2 b3 b4 : UInt8) (rest)
    (h0 : contBit b0 = true) (h1 : contBit b1 = true)
    (h2 : contBit b2 = true) (h3 : contBit b3 = true)
    (h4 : contBit b4 = true) :
    decodeLoop c 0 0 (b0::b1::b2::b3::b4::rest) = none := by
  rw [step_cont c 0 0 b0 (b1::b2::b3::b4::rest) h0 (by decide)]
  have ha : (0 + payload b0 * 2^0) = payload b0 := by simp
  have hs : (0 + groupBits) = 7 := by simp [groupBits]
  rw [ha, hs]
  rw [step_cont c (payload b0) 7 b1 (b2::b3::b4::rest) h1 (by decide)]
  have hs1 : (7 + groupBits) = 14 := by simp [groupBits]
  rw [hs1]
  rw [step_cont c (payload b0 + payload b1 * 2^7) 14 b2 (b3::b4::rest) h2
        (by decide)]
  have hs2 : (14 + groupBits) = 21 := by simp [groupBits]
  rw [hs2]
  rw [step_cont c (payload b0 + payload b1 * 2^7 + payload b2 * 2^14) 21 b3
        (b4::rest) h3 (by decide)]
  have hs3 : (21 + groupBits) = 28 := by simp [groupBits]
  rw [hs3]
  exact guard_at_28 c _ b4 rest h4

/-- A five-byte record whose fifth group carries 16 or more payload units
overflows 32 bits (`16 * 2^28 = 2^32`) and is rejected in either dialect. -/
theorem reject_overflow_fifth_byte (c : Bool)
    (b0 b1 b2 b3 b4 : UInt8) (rest)
    (h0 : contBit b0 = true) (h1 : contBit b1 = true)
    (h2 : contBit b2 = true) (h3 : contBit b3 = true)
    (h4 : isTerminator b4) (hhigh : payload b4 ≥ 16) :
    decodeLoop c 0 0 (b0::b1::b2::b3::b4::rest) = none := by
  rw [step_cont c 0 0 b0 (b1::b2::b3::b4::rest) h0 (by decide)]
  have ha : (0 + payload b0 * 2^0) = payload b0 := by simp
  have hs : (0 + groupBits) = 7 := by simp [groupBits]
  rw [ha, hs]
  rw [step_cont c (payload b0) 7 b1 (b2::b3::b4::rest) h1 (by decide)]
  have hs1 : (7 + groupBits) = 14 := by simp [groupBits]
  rw [hs1]
  rw [step_cont c (payload b0 + payload b1 * 2^7) 14 b2 (b3::b4::rest) h2
        (by decide)]
  have hs2 : (14 + groupBits) = 21 := by simp [groupBits]
  rw [hs2]
  rw [step_cont c (payload b0 + payload b1 * 2^7 + payload b2 * 2^14) 21 b3
        (b4::rest) h3 (by decide)]
  have hs3 : (21 + groupBits) = 28 := by simp [groupBits]
  rw [hs3]
  let acc4 := payload b0 + payload b1 * 2^7 + payload b2 * 2^14 +
    payload b3 * 2^21
  simp only [decodeLoop]
  rw [ite_eq_left h4]
  have hacc4 : acc4 + payload b4 * 2^28 > maxUInt32 := by
    have h16 : payload b4 * 2^28 ≥ 2^32 := by
      have hle : payload b4 * 2^28 ≥ 16 * 2^28 :=
        Nat.mul_le_mul_right (2^28) hhigh
      have h32 : 16 * 2^28 = 2^32 := by decide
      rw [h32] at hle
      exact hle
    have hge : acc4 + payload b4 * 2^28 ≥ 2^32 := by omega
    have hmax : maxUInt32 = 2^32 - 1 := rfl
    rw [hmax]
    omega
  cases c with
  | true =>
    by_cases hz : payload b4 = 0
    · rw [ite_eq_left (by simp [hz])]
    · rw [ite_eq_right (by simp [hz]), ite_eq_left hacc4]
  | false =>
    have hc0 : ¬(false && decide (28 > 0) && decide (payload b4 = 0)) := by simp
    rw [ite_eq_right hc0, ite_eq_left hacc4]


/-- For a byte value, masking bit 7 yields either 0 or 128. -/
theorem mask128 (b : UInt8) :
    b.toNat &&& 128 = 0 ∨ b.toNat &&& 128 = 128 := by
  let n := b.toNat
  have hn : n < 256 := UInt8.toNat_lt b
  let x : Nat := n &&& 128
  have hle : x ≤ 128 := Nat.and_le_right
  have hmod : x % 128 = 0 := by
    have hmod2 : (n &&& 128) % 2^7 = (n % 2^7) &&& (128 % 2^7) :=
      Nat.and_mod_two_pow (a := n) (b := 128) (n := 7)
    have h7 : 2^7 = 128 := by decide
    simpa [h7] using hmod2
  have hdivmod : x = 128 * (x / 128) := by
    have : x = 128 * (x / 128) + x % 128 := (Nat.div_add_mod x 128).symm
    rw [this, hmod] <;> simp
  have hq : x / 128 = 0 ∨ x / 128 = 1 := by omega
  have hgoal : x = 0 ∨ x = 128 := by
    rcases hq with (hq | hq)
    · left; rw [hdivmod, hq] <;> simp
    · right; rw [hdivmod, hq] <;> simp
  rcases hgoal with (hgoal | hgoal)
  · exact Or.inl (by simpa [x] using hgoal)
  · exact Or.inr (by simpa [x] using hgoal)

/-- Any `UInt8` splits into its seven payload bits and its continuation bit. -/
theorem byte_split (b : UInt8) :
    b.toNat = payload b + (if contBit b then 128 else 0) := by
  have hmain : ∀ (n : Nat), n = b.toNat → n < 256 →
      n = payload b + (if contBit b then 128 else 0) := by
    intro n hn_eq hn
    have hmod : n % 128 = payload b := by
      have h127 : UInt8.toNat (0x7f : UInt8) = 127 := by
        simp [UInt8.toNat_ofNat_of_lt (by decide : (127 : Nat) < 256)]
      have hand : n &&& 127 = payload b := by
        rw [hn_eq]
        have : (b &&& 0x7f).toNat = b.toNat &&& 127 := by
          simp [UInt8.toNat_and, h127]
        exact this.symm ▸ rfl
      rw [← Nat.and_two_pow_sub_one_eq_mod n 7]
      exact hand
    have h128 : UInt8.toNat (0x80 : UInt8) = 128 := by
      simp [UInt8.toNat_ofNat_of_lt (by decide : (128 : Nat) < 256)]
    have hmask : n &&& 128 = (b &&& 0x80).toNat := by
      rw [hn_eq]
      simp [UInt8.toNat_and, h128] <;> rfl
    rcases mask128 b with (hm0 | hm128)
    · -- bit 7 clear: continuation false, n = payload
      have hcb0 : (b &&& 0x80).toNat = 0 := by
        simp [UInt8.toNat_and, h128]; exact hm0
      have hm0n : n &&& 128 = 0 := by
        rw [hmask, hcb0]
      have hcb : (b &&& 0x80).toNat = 0 := hcb0
      have hzero : (b &&& 0x80) = (0 : UInt8) := UInt8.toNat_inj.1 hcb
      have hcf : contBit b = false := by
        rw [contBit, hzero] <;> simp
      have hnlt : n < 128 := by
        have h7 : 2^7 = 128 := by decide
        have hdiv : (n &&& 2^7) / 2^7 = (n / 2^7) &&& (128 / 2^7) :=
          Nat.and_div_two_pow (a := n) (b := 128) (n := 7)
        have hstep : (n &&& 128) / 128 = (n / 128) % 2 := by
          rw [← h7, hdiv]
          have h128d : 128 / 128 = 1 := by decide
          rw [h128d, Nat.and_one_is_mod]
        have h0 : (n &&& 128) / 128 = 0 := by
          rw [hm0n] <;> simp
        have h1 : (n / 128) % 2 = 0 := by
          rw [← hstep, h0]
        have hq : n / 128 < 2 := by omega
        have hq0 : n / 128 = 0 := by omega
        omega
      have hnmod : n = n % 128 := (Nat.mod_eq_of_lt hnlt).symm
      have hg : n = payload b := by
        rw [hnmod, hmod]
      have hif : (if contBit b then 128 else 0) = 0 := by
        rw [hcf] <;> simp
      rw [hg, hif] <;> simp
    · -- bit 7 set: continuation true, n = payload + 128
      have hcb128 : (b &&& 0x80).toNat = 128 := by
        simp [UInt8.toNat_and, h128]; exact hm128
      have hm128n : n &&& 128 = 128 := by
        rw [hmask, hcb128]
      have hcb : (b &&& 0x80).toNat = 128 := hcb128
      have hnz : (b &&& 0x80) ≠ (0 : UInt8) := by
        intro heq; rw [heq] at hcb; simp at hcb
      have hct : contBit b = true := by
        rw [contBit] <;> simp [hnz]
      have hnge : n ≥ 128 := by
        have : n &&& 128 ≤ n := Nat.and_le_left
        rw [hm128n] at this; exact this
      have hdiv : n / 128 = 1 := by omega
      have hdecomp : n = n % 128 + 128 * (n / 128) :=
        (Nat.mod_add_div n 128).symm
      have hfinal : n = payload b + 128 := by
        rw [hdecomp, hdiv, hmod] <;> simp <;> omega
      have hif : (if contBit b then 128 else 0) = 128 := by
        rw [hct] <;> simp
      rw [hfinal, hif] <;> simp
  exact hmain b.toNat rfl (UInt8.toNat_lt b)
/-
A strict decode entered at positive shift always adds a strictly positive
amount: a terminating zero group is rejected by the canonical guard, and
continuation bytes only postpone that terminator.
-/
theorem strict_growth :
    ∀ (acc shift : Nat), 0 < shift →
      ∀ (bs : List UInt8) (d : Decoded),
        decodeLoop true acc shift bs = some d → d.rest = [] → acc < d.value := by
  intro acc shift hs bs
  induction bs generalizing acc shift with
  | nil =>
    intro d h _
    simp [decodeLoop] at h
  | cons b rest ih =>
    intro d h htail
    simp only [decodeLoop] at h
    by_cases ht : isTerminator b
    · rw [ite_eq_left ht] at h
      by_cases hc : true && decide (shift > 0) && decide (payload b = 0)
      · rw [ite_eq_left hc] at h; contradiction
      · rw [ite_eq_right hc] at h
        by_cases ho : acc + payload b * 2^shift > maxUInt32
        · rw [ite_eq_left ho] at h; contradiction
        · rw [ite_eq_right ho] at h
          have hraw : ⟨acc + payload b * 2^shift, rest⟩ = d := by
            simpa [Option.some_inj] using h
          have hinj : d = ⟨acc + payload b * 2^shift, rest⟩ := hraw.symm
          have hrest : rest = [] := by
            rw [hinj] at htail; exact htail
          have hne : payload b ≠ 0 := by simpa [hs] using hc
          have hp : 0 < payload b := Nat.pos_of_ne_zero hne
          have hval : d.value = acc + payload b * 2^shift := by
            rw [hinj] <;> rfl
          rw [hval]
          exact Nat.lt_add_of_pos_right
            (Nat.mul_pos hp (Nat.pow_pos (by decide : (0:Nat) < 2)))
    · rw [ite_eq_right ht] at h
      by_cases hg : shift + groupBits ≥ groupBits * maxBytes
      · rw [ite_eq_left hg] at h; contradiction
      · rw [ite_eq_right hg] at h
        have hs' : 0 < shift + groupBits := by omega
        let acc' := acc + payload b * 2^shift
        have hle : acc ≤ acc' := Nat.le_add_right acc (payload b * 2^shift)
        have hih2 : acc' < d.value :=
          ih acc' (shift + groupBits) hs' d h htail
        exact Nat.lt_of_le_of_lt hle hih2

/-
Generalised canonical uniqueness: when the strict engine consumes exactly
`encodeGo v`'s worth of value with an empty tail, the input bytes must be
`encodeGo v`.
-/
theorem loop_unique :
    ∀ (v acc shift : Nat), 0 < v →
      acc + v * 2^shift ≤ maxUInt32 →
      ∀ (bs : List UInt8),
        decodeLoop true acc shift bs = some ⟨acc + v * 2^shift, []⟩ →
          bs = encodeGo v := by
  intro v
  induction v using WellFounded.induction Nat.lt_wfRel.wf with
  | h v ih =>
    intro acc shift hv hbound bs h
    cases bs with
    | nil => simp [decodeLoop] at h
    | cons b rest =>
      simp only [decodeLoop] at h
      let low : Nat := v % 128
      let high : Nat := v / 128
      let benc : UInt8 :=
        low.toUInt8 ||| (if high = 0 then (0 : UInt8) else 0x80)
      have hlow : low < 128 := Nat.mod_lt v (by decide)
      have hdiv : v = low + 128 * high := (Nat.mod_add_div v 128).symm
      by_cases ht : isTerminator b
      · -- terminator at the head: one-byte record, so v < 128 and high = 0
        rw [ite_eq_left ht] at h
        by_cases hc : true && decide (shift > 0) && decide (payload b = 0)
        · rw [ite_eq_left hc] at h; contradiction
        · rw [ite_eq_right hc] at h
          by_cases ho : acc + payload b * 2^shift > maxUInt32
          · rw [ite_eq_left ho] at h; contradiction
          · rw [ite_eq_right ho] at h
            have hinj : (⟨acc + payload b * 2^shift, rest⟩ : Decoded) =
                ⟨acc + v * 2^shift, []⟩ := by
              simpa [Option.some_inj] using h
            have hboth : acc + payload b * 2^shift = acc + v * 2^shift ∧
                rest = [] := by
              exact ⟨by exact congrArg Decoded.value hinj,
                by exact congrArg Decoded.rest hinj⟩
            have hrest : rest = [] := hboth.2
            have heqval : acc + payload b * 2^shift = acc + v * 2^shift :=
              hboth.1
            have hmul : payload b * 2^shift = v * 2^shift := by omega
            have hcomm : 2^shift * payload b = 2^shift * v := by
              have : 2^shift * payload b = payload b * 2^shift := by
                rw [Nat.mul_comm]
              rw [this, hmul, Nat.mul_comm]
            have hpb : payload b = v :=
              Nat.mul_left_cancel (Nat.pow_pos (by decide : (0:Nat) < 2)) hcomm
            have hv128 : v < 128 := by
              rw [← hpb]; exact payload_lt128 b
            have hh : high = 0 := by
              simp [high, Nat.div_eq_of_lt hv128]
            have hsplit : b.toNat = payload b +
                (if contBit b then 128 else 0) := byte_split b
            have hterm : contBit b = false := by
              simp [isTerminator] at ht <;> exact ht
            have hb : b = v.toUInt8 := by
              have hbn : b.toNat = v := by
                rw [hsplit, hterm, hpb] <;> simp
              apply UInt8.toNat_inj.1
              rw [hbn]
              exact (UInt8.toNat_ofNat_of_lt
                (Nat.lt_trans hv128 (by decide : (128 : Nat) < 256))).symm
            have henc : encodeGo v = [benc] := by
              rw [encodeGo_eq v hv]
              have hdiv0 : v / 128 = 0 := hh
              have hgo : encodeGo (v / 128) = [] := by
                rw [hdiv0, encodeGo.eq_1 0]
                exact dite_eq_left rfl
              have hloweq : low = v % 128 := rfl
              have hhigheq : high = v / 128 := rfl
              have hbenc0 : ((v % 128).toUInt8 |||
                  (if v / 128 = 0 then (0 : UInt8) else 0x80)) = benc := by
                exact hloweq ▸ hhigheq ▸ rfl
              rw [hgo, hbenc0]
            have hbenc0 : benc = low.toUInt8 := by
              simp [benc, hh]
            have hlowv : low = v := Nat.mod_eq_of_lt hv128
            have hbencb : benc = b := by
              rw [hbenc0, hlowv, hb]
            rw [henc, hrest, hbencb]
      · -- continuation byte
        rw [ite_eq_right ht] at h
        by_cases hg : shift + groupBits ≥ groupBits * maxBytes
        · rw [ite_eq_left hg] at h; contradiction
        · rw [ite_eq_right hg] at h
          have hif : isTerminator b = false := by simpa using ht
          have hcb : contBit b = true := by
            have h1 : (!contBit b) = false := by
              simpa [isTerminator] using hif
            cases hx : contBit b
            · simp [hx] at h1
            · rfl
          let acc' : Nat := acc + payload b * 2^shift
          let shift' : Nat := shift + groupBits
          have hpow : 2^shift' = 128 * 2^shift := by
            have he : shift' = shift + 7 := by simp [shift', groupBits]
            rw [he, Nat.pow_add]
            have h128 : 2^7 = 128 := by decide
            rw [h128, Nat.mul_comm]
          -- read the suffix's added contribution off the pinned result value
          have hsub : decodeLoop true acc' shift' rest =
              some ⟨acc + v * 2^shift, []⟩ := h
          have hsp : 0 < shift' := by simp [shift', groupBits]
          have hgt : acc' < acc + v * 2^shift :=
            strict_growth acc' shift' hsp rest
              ⟨acc + v * 2^shift, []⟩ hsub rfl
          have hbal : payload b * 2^shift +
              ((acc + v * 2^shift) - acc') = v * 2^shift := by omega
          -- the suffix contribution is itself a multiple of 2^shift'; every
          -- group below shift' lands on a 7-bit boundary, so factor it out
          have hfactor : ∀ (acc0 shift0 : Nat) (cs : List UInt8)
              (d : Decoded), 0 < shift0 →
              decodeLoop true acc0 shift0 cs = some d → d.rest = [] →
                ∃ w : Nat, d.value = acc0 + w * 2^shift0 := by
            intro acc0 shift0 cs
            induction cs generalizing acc0 shift0 with
            | nil =>
              intro d _ hdec _
              simp [decodeLoop] at hdec
            | cons c cs2 ih2 =>
              intro d hpos hdec htail
              simp only [decodeLoop] at hdec
              by_cases htc : isTerminator c
              · rw [ite_eq_left htc] at hdec
                by_cases hcc : true && decide (shift0 > 0) && decide (payload c = 0)
                · rw [ite_eq_left hcc] at hdec; contradiction
                · rw [ite_eq_right hcc] at hdec
                  by_cases hoc : acc0 + payload c * 2^shift0 > maxUInt32
                  · rw [ite_eq_left hoc] at hdec; contradiction
                  · rw [ite_eq_right hoc] at hdec
                    have hinj : (⟨acc0 + payload c * 2^shift0, cs2⟩ : Decoded) = d := by
                      simp at hdec <;> exact hdec
                    exact ⟨payload c,
                      congrArg Decoded.value hinj.symm⟩
              · rw [ite_eq_right htc] at hdec
                by_cases hgc : shift0 + groupBits ≥ groupBits * maxBytes
                · rw [ite_eq_left hgc] at hdec; contradiction
                · rw [ite_eq_right hgc] at hdec
                  have hpos2 : 0 < shift0 + groupBits := by omega
                  have ⟨w2, hw2⟩ := ih2 (acc0 + payload c * 2^shift0)
                    (shift0 + groupBits) d hpos2 hdec htail
                  refine ⟨payload c + 128 * w2, ?_⟩
                  have hsp2 : 2^(shift0 + groupBits) = 128 * 2^shift0 := by
                    have he : shift0 + groupBits = shift0 + 7 := by simp [groupBits]
                    rw [he, Nat.pow_add]
                    have h128 : 2^7 = 128 := by decide
                    rw [h128, Nat.mul_comm]
                  rw [hw2, hsp2]
                  have hrearr : acc0 + payload c * 2^shift0 + w2 * (128 * 2^shift0) =
                      acc0 + (payload c + 128 * w2) * 2^shift0 := by
                    rw [Nat.add_assoc, Nat.add_mul]
                    have h : (128 * w2) * 2^shift0 = w2 * (128 * 2^shift0) := by
                      calc (128 * w2) * 2^shift0
                          = 128 * (w2 * 2^shift0) := by rw [Nat.mul_assoc]
                        _ = w2 * 2^shift0 * 128 := by rw [Nat.mul_comm 128 (w2 * 2^shift0)]
                        _ = w2 * (2^shift0 * 128) := by rw [Nat.mul_assoc]
                        _ = w2 * (128 * 2^shift0) := by rw [Nat.mul_comm (2^shift0) 128]
                    rw [h]
                  exact hrearr
          have ⟨w, hw⟩ := hfactor acc' shift' rest
            ⟨acc + v * 2^shift, []⟩ hsp hsub rfl
          have hweq : acc + v * 2^shift = acc' + w * 2^shift' := hw
          rw [hpow] at hweq
          have hdiv2 : w * 128 * 2^shift + payload b * 2^shift = v * 2^shift := by
            have hacc : acc' = acc + payload b * 2^shift := by simp [acc']
            rw [hacc] at hweq
            have : acc + v * 2^shift =
                acc + payload b * 2^shift + w * (128 * 2^shift) := hweq
            have hrearr : w * (128 * 2^shift) = w * 128 * 2^shift := by
              rw [Nat.mul_assoc]
            rw [hrearr] at this
            omega
          have h10 : (payload b + 128 * w) * 2^shift = v * 2^shift := by
            have hcomm : (128 * w) * 2^shift = w * (128 * 2^shift) := by
              calc (128 * w) * 2^shift
                  = 128 * (w * 2^shift) := by rw [Nat.mul_assoc]
                _ = w * 2^shift * 128 := by rw [Nat.mul_comm 128 (w * 2^shift)]
                _ = w * (2^shift * 128) := by rw [Nat.mul_assoc]
                _ = w * (128 * 2^shift) := by rw [Nat.mul_comm (2^shift) 128]
            have : (payload b + 128 * w) * 2^shift =
                payload b * 2^shift + w * (128 * 2^shift) := by
              rw [Nat.add_mul, hcomm] <;> rfl
            have hcomm2 : w * (128 * 2^shift) =
                w * 128 * 2^shift := by rw [Nat.mul_assoc]
            rw [this, hcomm2]
            have hfinal : payload b * 2^shift + w * 128 * 2^shift =
                v * 2^shift := by
              rw [Nat.add_comm]
              exact hdiv2
            exact hfinal
          have h10c : 2^shift * (payload b + 128 * w) = 2^shift * v := by
            calc 2^shift * (payload b + 128 * w)
                = (payload b + 128 * w) * 2^shift := by rw [Nat.mul_comm]
              _ = v * 2^shift := h10
              _ = 2^shift * v := by rw [Nat.mul_comm]
          have h11 : payload b + 128 * w = v :=
            Nat.mul_left_cancel (Nat.pow_pos (by decide : (0 : Nat) < 2)) h10c
          have hwdiv : w = high := by
            have heq : payload b + 128 * w = low + 128 * high := by
              rw [h11, hdiv]
            have hpb128 : payload b < 128 := payload_lt128 b
            -- unique quotient/remainder decomposition modulo 128
            have hmod_l : (payload b + 128 * w) % 128 = payload b := by
              have h1 := Nat.add_mul_mod_self_left (payload b) 128 w
              rw [h1, Nat.mod_eq_of_lt hpb128]
            have hmod_r : (low + 128 * high) % 128 = low := by
              have h1 := Nat.add_mul_mod_self_left low 128 high
              rw [h1, Nat.mod_eq_of_lt hlow]
            have hpb_low : payload b = low := by
              rw [← hmod_l, heq, hmod_r]
            have hdiv_l : (payload b + 128 * w) / 128 = w := by
              have h1 : (payload b + 128 * w) / 128 =
                  (payload b) / 128 + w := Nat.add_mul_div_left (payload b) w (by decide)
              rw [h1, Nat.div_eq_of_lt hpb128] <;> simp
            have hdiv_r : (low + 128 * high) / 128 = high := by
              have h1 : (low + 128 * high) / 128 =
                  low / 128 + high := Nat.add_mul_div_left low high (by decide)
              rw [h1, Nat.div_eq_of_lt hlow] <;> simp
            rw [← hdiv_l, heq, hdiv_r]
          by_cases hh : high = 0
          · -- w = high = 0: suffix contributes nothing, so the target value
            -- equals acc', contradicting the strict growth lemma
            have hw0 : w = 0 := by rw [hwdiv, hh]
            have hval : (⟨acc + v * 2^shift, []⟩ : Decoded).value =
                acc' + w * 2^shift' := hw
            have heq0 : acc + v * 2^shift = acc' := by
              rw [hw0] at hval
              simpa using hval
            rw [heq0] at hgt
            exact False.elim (Nat.lt_irrefl acc' hgt)
          · have hpos : 0 < high := Nat.pos_of_ne_zero hh
            have hlt : high < v := Nat.div_lt_self hv (by decide)
            have hb2 : acc' + high * 2^shift' ≤ maxUInt32 := by
              have hval2 : (⟨acc + v * 2^shift, []⟩ : Decoded).value =
                  acc' + w * 2^shift' := hw
              have : acc' + high * 2^shift' = acc + v * 2^shift := by
                have hsub2 : acc' + high * 2^shift' = acc' + w * 2^shift' := by
                  rw [hwdiv]
                rw [hsub2]
                exact hval2.symm
              rw [this]; exact hbound
            have hsub' : decodeLoop true acc' shift' rest =
                some ⟨acc' + high * 2^shift', []⟩ := by
              have hval2 : (⟨acc + v * 2^shift, []⟩ : Decoded).value =
                  acc' + w * 2^shift' := hw
              have heqval : acc + v * 2^shift = acc' + high * 2^shift' := by
                have hsub2 : acc' + high * 2^shift' = acc' + w * 2^shift' := by
                  rw [hwdiv]
                have h3 : acc + v * 2^shift = acc' + w * 2^shift' := by
                  simpa using hval2
                rw [hsub2]; exact h3
              rw [heqval] at hsub
              exact hsub
            have hrest_eq : rest = encodeGo high :=
              ih high hlt acc' shift' hpos hb2 rest hsub'
            have hpb : payload b = low := by omega
            have hbenc_cont : contBit benc = true := by
              have hne : v / 128 ≠ 0 := by omega
              have h := (encodeGo_head_cont v hv).mpr hne
              have hbdef : benc =
                  (v % 128).toUInt8 ||| (if v / 128 = 0 then (0 : UInt8) else 0x80) := by
                simp [benc, high, low]
              rw [hbdef]
              exact h
            have hbenc_payload : payload benc = low := encodeGo_head_payload v hv
            have hbbyte : b = benc := by
              apply UInt8.toNat_inj.1
              rw [byte_split b, byte_split benc,
                hcb, hbenc_cont, hpb, hbenc_payload] <;> simp
            have : b :: rest = encodeGo v := by
              rw [hbbyte, hrest_eq]
              exact (encodeGo_eq v hv).symm
            exact this
/-- Strict success on the whole input (empty tail) for a positive value means
the input is byte-for-byte the canonical encoding. -/
theorem strict_reencode_bytes (v : Nat) (hv : 0 < v) (hbound : v ≤ maxUInt32)
    (bs : List UInt8) (h : decodeStrict bs = some ⟨v, []⟩) :
    encode v hbound = bs := by
  have hloop : decodeLoop true 0 0 bs = some ⟨0 + v * 2^0, []⟩ := by
    simpa [decodeStrict] using h
  have hmain := loop_unique v 0 0 hv (by simpa using hbound) bs
  have : bs = encodeGo v := hmain hloop
  have he : encode v hbound = encodeGo v := by
    simp [encode, Nat.ne_of_gt hv]
  rw [he, this]

/-- Zero likewise has the unique strict one-byte encoding `[0]`. -/
theorem strict_zero_unique (bs : List UInt8)
    (h : decodeStrict bs = some ⟨0, []⟩) : bs = [0] := by
  cases bs with
  | nil => simp [decodeStrict, decodeLoop] at h
  | cons b rest =>
    simp only [decodeStrict, decodeLoop] at h
    by_cases ht : isTerminator b
    · rw [ite_eq_left ht] at h
      by_cases hc : true && decide (0 > 0) && decide (payload b = 0)
      · rw [ite_eq_left hc] at h; contradiction
      · rw [ite_eq_right hc] at h
        by_cases ho : 0 + payload b * 2^0 > maxUInt32
        · rw [ite_eq_left ho] at h; contradiction
        · rw [ite_eq_right ho] at h
          have hinj : (⟨0 + payload b * 2^0, rest⟩ : Decoded) = ⟨0, []⟩ := by
            simpa using h
          have heq : 0 + payload b * 2^0 = 0 := congrArg Decoded.value hinj
          have hrest : rest = [] := congrArg Decoded.rest hinj
          have hp0 : payload b = 0 := by omega
          have hterm : contBit b = false := by
            have h1 : isTerminator b = true := ht
            simpa [isTerminator] using h1
          have hb0 : b = (0 : UInt8) := by
            have : b.toNat = 0 := by
              rw [byte_split b, hterm, hp0] <;> simp
            exact UInt8.toNat_inj.1 this
          rw [hb0, hrest]
    · rw [ite_eq_right ht] at h
      by_cases hg : 0 + groupBits ≥ groupBits * maxBytes
      · rw [ite_eq_left hg] at h; contradiction
      · rw [ite_eq_right hg] at h
        have hsp : 0 < 0 + groupBits := by simp [groupBits]
        have hh : decodeLoop true (payload b) (0 + groupBits) rest =
            some ⟨0, []⟩ := by simpa using h
        have hgrow : payload b < (0 : Nat) :=
          strict_growth (payload b) (0 + groupBits)
            hsp rest ⟨0, []⟩ hh rfl
        exact absurd hgrow (Nat.not_lt_zero (payload b))

/-
Lenient value bound: a lenient record of `k` bytes decodes to a value at most
`acc + 2^shift * (2^(7k) - 1)`. Generalised over the running accumulator and
shift. Equivalently the value fits in `7k` payload bits above `acc`.
-/
theorem lenient_bound :
    ∀ (acc shift : Nat) (bs : List UInt8) (d : Decoded),
      decodeLoop false acc shift bs = some d → d.rest = [] →
        d.value ≤ acc + 2^shift * (2^(7 * bs.length) - 1) := by
  intro acc shift bs
  induction bs generalizing acc shift with
  | nil =>
    intro d h _
    simp [decodeLoop] at h
  | cons b rest ih =>
    intro d h htail
    simp only [decodeLoop] at h
    by_cases ht : isTerminator b
    · rw [ite_eq_left ht] at h
      have hc0 : ¬(false && decide (shift > 0) && decide (payload b = 0)) := by simp
      rw [ite_eq_right hc0] at h
      by_cases ho : acc + payload b * 2^shift > maxUInt32
      · rw [ite_eq_left ho] at h; contradiction
      · rw [ite_eq_right ho] at h
        have hinj : (⟨acc + payload b * 2^shift, rest⟩ : Decoded) = d := by
          simpa using h
        have heq : d.value = acc + payload b * 2^shift :=
          (congrArg Decoded.value hinj).symm
        have hrest : (⟨acc + payload b * 2^shift, rest⟩ : Decoded).rest = d.rest :=
          congrArg Decoded.rest hinj
        have hlen : rest = [] := by
          simpa using htail ▸ hrest
        have hpb : payload b ≤ 127 := Nat.lt_succ_iff.mp (payload_lt128 b)
        have hmul_le : 2^shift * payload b ≤ 2^shift * 127 :=
          Nat.mul_le_mul_left (2^shift) hpb
        have hcomm : payload b * 2^shift = 2^shift * payload b := by
          rw [Nat.mul_comm]
        rw [hlen, heq]
        simp
        rw [hcomm]
        exact hmul_le
    · rw [ite_eq_right ht] at h
      by_cases hg : shift + groupBits ≥ groupBits * maxBytes
      · rw [ite_eq_left hg] at h; contradiction
      · rw [ite_eq_right hg] at h
        let acc' : Nat := acc + payload b * 2^shift
        let shift' : Nat := shift + groupBits
        let m := rest.length
        have ih' := ih acc' shift' d h htail
        have hpow : 2^shift' = 128 * 2^shift := by
          have he : shift' = shift + 7 := by simp [shift', groupBits]
          rw [he, Nat.pow_add]
          have h128 : 2^7 = 128 := by decide
          rw [h128, Nat.mul_comm]
        let q : Nat := 2^(7 * m) - 1
        have hq1 : q + 1 = 2^(7 * m) := by
          simp [q, Nat.sub_add_cancel
            (Nat.pow_pos (by decide : (0 : Nat) < 2))]
        have h1 : acc' + 2^shift' * q =
            acc + 2^shift * (payload b + 128 * q) := by
          rw [hpow]
          have hs : acc' = acc + payload b * 2^shift := by simp [acc']
          rw [hs]
          have hc : payload b * 2^shift = 2^shift * payload b := by
            rw [Nat.mul_comm]
          rw [hc]
          have hdist : (128 * 2^shift) * q = 2^shift * (128 * q) := by
            calc (128 * 2^shift) * q
                = 128 * (2^shift * q) := by rw [Nat.mul_assoc]
              _ = (2^shift * q) * 128 := by rw [Nat.mul_comm]
              _ = 2^shift * (q * 128) := by rw [Nat.mul_assoc]
              _ = 2^shift * (128 * q) := by rw [Nat.mul_comm q 128]
          calc acc + 2^shift * payload b + (128 * 2^shift) * q
              = acc + 2^shift * payload b + 2^shift * (128 * q) := by
                rw [hdist]
            _ = acc + (2^shift * payload b + 2^shift * (128 * q)) := by
                rw [Nat.add_assoc]
            _ = acc + 2^shift * (payload b + 128 * q) := by
                apply congrArg (fun x => acc + x)
                exact (Nat.mul_add (2^shift) (payload b) (128 * q)).symm
        rw [h1] at ih'
        have hpb' : payload b ≤ 127 := Nat.lt_succ_iff.mp (payload_lt128 b)
        have hle : payload b + 128 * q ≤ 2^(7 * (m + 1)) - 1 := by
          have hp7 : 2^(7 * (m + 1)) - 1 = 127 + 128 * q := by
            have heq : 7 * (m + 1) = 7 * m + 7 := by omega
            have h : 2^(7 * (m + 1)) = 128 * 2^(7 * m) := by
              rw [heq, Nat.pow_add]
              have h128 : 2^7 = 128 := by decide
              rw [h128, Nat.mul_comm]
            rw [h]
            rw [← hq1]
            rw [Nat.mul_add] <;> omega
          rw [hp7]
          exact Nat.add_le_add_iff_right.mpr hpb'
        have hmul : 2^shift * (payload b + 128 * q) ≤
            2^shift * (2^(7 * (m + 1)) - 1) :=
          Nat.mul_le_mul_left (2^shift) hle
        exact Nat.le_trans ih' (Nat.add_le_add_left hmul acc)

/-
Lenient re-encoding to the shortest representation.

The decode loop's own overflow guard already rejects any value above
`maxUInt32`, so a lenient success on an empty tail is by construction in
range. Together with `strict_roundtrip` and the strict uniqueness theorems,
re-encoding the recovered value produces the unique canonical bytes: any
sequence the strict engine accepts for that value on an empty tail must equal
the canonical encoding, hence no shorter representation exists.
-/

/-- Lenient success with an empty tail at the top level produces an in-range
value: the terminating step is the only place the accumulator becomes final,
and its overflow guard rejects any value above `maxUInt32`. -/
theorem lenient_in_range (bs : List UInt8) (v : Nat)
    (h : decodeLenient bs = some ⟨v, []⟩) : v ≤ maxUInt32 := by
  have hmain : ∀ (acc shift : Nat) (cs : List UInt8) (d : Decoded),
      decodeLoop false acc shift cs = some d → d.rest = [] →
      d.value ≤ maxUInt32 := by
    intro acc shift cs
    induction cs generalizing acc shift with
    | nil =>
      intro d h _
      simp [decodeLoop] at h
    | cons b rest ih =>
      intro d h htail
      simp only [decodeLoop] at h
      by_cases ht : isTerminator b
      · rw [ite_eq_left ht] at h
        have hc0 : ¬(false && decide (shift > 0) && decide (payload b = 0)) := by simp
        rw [ite_eq_right hc0] at h
        by_cases ho : acc + payload b * 2^shift > maxUInt32
        · rw [ite_eq_left ho] at h; contradiction
        · rw [ite_eq_right ho] at h
          have hinj : (⟨acc + payload b * 2^shift, rest⟩ : Decoded) = d := by
            simpa using h
          have heq : d.value = acc + payload b * 2^shift :=
            (congrArg Decoded.value hinj).symm
          rw [heq]
          exact Nat.le_of_not_gt ho
      · rw [ite_eq_right ht] at h
        by_cases hg : shift + groupBits ≥ groupBits * maxBytes
        · rw [ite_eq_left hg] at h; contradiction
        · rw [ite_eq_right hg] at h
          exact ih (acc + payload b * 2^shift) (shift + groupBits) d h htail
  simpa [decodeLenient] using hmain 0 0 bs ⟨v, []⟩ h rfl

/-- The full shortest-form statement: a leniently decoded, in-range value
re-encodes to canonical bytes that strictly round-trip, and every other
sequence the strict engine accepts for that value on an empty tail is exactly
that same canonical sequence — so it is the unique shortest representation. -/
theorem lenient_reencode_shortest (v : Nat) (hbound : v ≤ maxUInt32)
    (bs : List UInt8)
    (_h : decodeLenient bs = some ⟨v, []⟩) :
    decodeStrict (encode v hbound) = some ⟨v, []⟩ ∧
    ∀ (cs : List UInt8), decodeStrict cs = some ⟨v, []⟩ →
      cs = encode v hbound := by
  have hrt : decodeStrict (encode v hbound) = some ⟨v, []⟩ :=
    strict_roundtrip v hbound
  have huniq : ∀ (cs : List UInt8), decodeStrict cs = some ⟨v, []⟩ →
      cs = encode v hbound := by
    intro cs hcs
    by_cases hz : v = 0
    · subst hz
      have h0 : cs = [0] := strict_zero_unique cs hcs
      rw [h0]
      simp [encode]
    · have hpos : 0 < v := Nat.pos_of_ne_zero hz
      exact (strict_reencode_bytes v hpos hbound cs hcs).symm
  exact ⟨hrt, huniq⟩

end Telemetry.LEB128
