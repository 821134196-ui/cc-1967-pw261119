import Telemetry.LEB128

open Telemetry.LEB128

/-- For a byte value, masking bit 7 yields either 0 or 128. -/
theorem scratch_mask128 (b : UInt8) :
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
theorem scratch_byte_split (b : UInt8) :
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
    rcases scratch_mask128 b with (hm0 | hm128)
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
theorem scratch_strict_growth :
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
theorem scratch_loop_unique :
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
                (if contBit b then 128 else 0) := scratch_byte_split b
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
            scratch_strict_growth acc' shift' hsp rest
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
              rw [scratch_byte_split b, scratch_byte_split benc,
                hcb, hbenc_cont, hpb, hbenc_payload] <;> simp
            have : b :: rest = encodeGo v := by
              rw [hbbyte, hrest_eq]
              exact (encodeGo_eq v hv).symm
            exact this

/-- Strict success on the whole input (empty tail) for a positive value means
the input is byte-for-byte the canonical encoding. -/
theorem scratch_strict_bytes (v : Nat) (hv : 0 < v) (hbound : v ≤ maxUInt32)
    (bs : List UInt8) (h : decodeStrict bs = some ⟨v, []⟩) :
    encode v hbound = bs := by
  have hloop : decodeLoop true 0 0 bs = some ⟨0 + v * 2^0, []⟩ := by
    simpa [decodeStrict] using h
  have hmain := scratch_loop_unique v 0 0 hv (by simpa using hbound) bs
  have : bs = encodeGo v := hmain hloop
  have he : encode v hbound = encodeGo v := by
    simp [encode, Nat.ne_of_gt hv]
  rw [he, this]

/-- Zero likewise has the unique strict one-byte encoding `[0]`. -/
theorem scratch_strict_zero (bs : List UInt8)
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
              rw [scratch_byte_split b, hterm, hp0] <;> simp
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
          scratch_strict_growth (payload b) (0 + groupBits)
            hsp rest ⟨0, []⟩ hh rfl
        exact absurd hgrow (Nat.not_lt_zero (payload b))

/-
Lenient value bound: a lenient record of `k` bytes decodes to a value at most
`acc + 2^shift * (2^(7k) - 1)`. Generalised over the running accumulator and
shift. Equivalently the value fits in `7k` payload bits above `acc`.
-/
theorem scratch_lenient_bound :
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
theorem scratch_lenient_in_range (bs : List UInt8) (v : Nat)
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
theorem scratch_lenient_reencode_shortest (v : Nat) (hbound : v ≤ maxUInt32)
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
