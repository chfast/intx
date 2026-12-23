import IntxRV.Div256
import IntxRV.Memset
import IntxRV.Knuth3
import IntxRV.Bits
/-!
# The normalization of the operands of the Knuth division

The lemmas that the instances of `udivrem_knuth()` share: the values of the operands shifted left
by the count of the leading zeros of the divisor, the count of the words to divide
(`knuth_ulen`), and the memory of the result around the call.
-/

namespace IntxRV

/-- u < v from the count `mm + [b ≤ a] ≤ n` of the words of u to divide, for the top word `a` of
the `mm` words of u and the top word `b` of the `n` words of v. -/
theorem ult_of_count {U V a b mm n : Nat} (hmm : 1 ≤ mm) (ha : a < 2 ^ 64)
    (hU : U < (a + 1) * 2 ^ (64 * (mm - 1))) (hV : b * 2 ^ (64 * (n - 1)) ≤ V)
    (hb : n = 1 ∨ 0 < b) (h : mm + (if b ≤ a then 1 else 0) ≤ n) : U < V := by
  split_ifs at h with hba
  · have hb0 : 0 < b := by rcases hb with hb | hb <;> omega
    calc U < (a + 1) * 2 ^ (64 * (mm - 1)) := hU
      _ ≤ 2 ^ 64 * 2 ^ (64 * (mm - 1)) := Nat.mul_le_mul_right _ ha
      _ = 2 ^ (64 * mm) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (64 * (n - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ b * 2 ^ (64 * (n - 1)) := Nat.le_mul_of_pos_left _ hb0
      _ ≤ V := hV
  · calc U < (a + 1) * 2 ^ (64 * (mm - 1)) := hU
      _ ≤ b * 2 ^ (64 * (mm - 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ b * 2 ^ (64 * (n - 1)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ V := hV

/-- The normalized numerator `U * 2^s` of the Knuth division fits in the `ulen` words to divide,
and its top `n` of them are less than the normalized divisor. -/
theorem knuth_ulen {U V a b mm n s ulen : Nat} (hmm : 1 ≤ mm) (hn : 1 ≤ n) (ha : a < 2 ^ 64)
    (hU : U < (a + 1) * 2 ^ (64 * (mm - 1))) (hVb : b * 2 ^ (64 * (n - 1)) ≤ V)
    (hVs : V * 2 ^ s < 2 ^ (64 * n)) (hs : s < 64) (hb0 : 0 < b)
    (hl : ulen = mm + if b ≤ a then 1 else 0) (hlen : n < ulen) :
    U * 2 ^ s < 2 ^ (64 * ulen) ∧ U * 2 ^ s / 2 ^ (64 * (ulen - n)) < V * 2 ^ s := by
  have hbs : b * 2 ^ s < 2 ^ 64 := by
    have e : 2 ^ (64 * n) = 2 ^ 64 * 2 ^ (64 * (n - 1)) := by rw [← pow_add]; congr 1; omega
    have : b * 2 ^ s * 2 ^ (64 * (n - 1)) < 2 ^ 64 * 2 ^ (64 * (n - 1)) := by
      calc b * 2 ^ s * 2 ^ (64 * (n - 1)) = b * 2 ^ (64 * (n - 1)) * 2 ^ s := by ring
        _ ≤ V * 2 ^ s := Nat.mul_le_mul_right _ hVb
        _ < _ := by rw [← e]; exact hVs
    exact Nat.lt_of_mul_lt_mul_right this
  have hUV : U < V * 2 ^ (64 * (ulen - n)) := by
    split_ifs at hl with hba
    · calc U < (a + 1) * 2 ^ (64 * (mm - 1)) := hU
        _ ≤ 2 ^ 64 * 2 ^ (64 * (mm - 1)) := Nat.mul_le_mul_right _ ha
        _ = 2 ^ (64 * (n - 1)) * 2 ^ (64 * (ulen - n)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ b * 2 ^ (64 * (n - 1)) * 2 ^ (64 * (ulen - n)) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hb0)
        _ ≤ V * 2 ^ (64 * (ulen - n)) := Nat.mul_le_mul_right _ hVb
    · calc U < (a + 1) * 2 ^ (64 * (mm - 1)) := hU
        _ ≤ b * 2 ^ (64 * (mm - 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = b * 2 ^ (64 * (n - 1)) * 2 ^ (64 * (ulen - n)) := by
          rw [Nat.mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ V * 2 ^ (64 * (ulen - n)) := Nat.mul_le_mul_right _ hVb
  constructor
  · split_ifs at hl with hba
    · calc U * 2 ^ s < (a + 1) * 2 ^ (64 * (mm - 1)) * 2 ^ 64 :=
            Nat.mul_lt_mul_of_lt_of_le hU (Nat.pow_le_pow_right (by norm_num) hs.le) (by positivity)
        _ ≤ 2 ^ 64 * 2 ^ (64 * (mm - 1)) * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
        _ = 2 ^ (64 * ulen) := by rw [← pow_add, ← pow_add]; congr 1; omega
    · calc U * 2 ^ s < (a + 1) * 2 ^ (64 * (mm - 1)) * 2 ^ s :=
            Nat.mul_lt_mul_of_pos_right hU (by positivity)
        _ ≤ b * 2 ^ (64 * (mm - 1)) * 2 ^ s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = b * 2 ^ s * 2 ^ (64 * (mm - 1)) := by ring
        _ < 2 ^ 64 * 2 ^ (64 * (mm - 1)) := Nat.mul_lt_mul_of_pos_right hbs (by positivity)
        _ = 2 ^ (64 * ulen) := by rw [← pow_add]; congr 1; omega
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc U * 2 ^ s < V * 2 ^ (64 * (ulen - n)) * 2 ^ s :=
          Nat.mul_lt_mul_of_pos_right hUV (by positivity)
      _ = V * 2 ^ s * 2 ^ (64 * (ulen - n)) := by ring

/-- The words of the divisor of 3 words shifted left by `s`, with the top bits of each word in the
next one, and no bits out of the top word. -/
theorem norm3_val (v0 v1 v2 s : Nat) (hs : s < 64) (h2 : v2 * 2 ^ s < 2 ^ 64) :
    v0 * 2 ^ s % 2 ^ 64 + 2 ^ 64 * ((v1 * 2 ^ s % 2 ^ 64 + v0 / 2 ^ (64 - s)) +
      2 ^ 64 * (v2 * 2 ^ s % 2 ^ 64 + v1 / 2 ^ (64 - s))) =
    (v0 + 2 ^ 64 * (v1 + 2 ^ 64 * v2)) * 2 ^ s := by
  have e0 := mul_two_pow_split v0 s hs
  have e1 := mul_two_pow_split v1 s hs
  rw [Nat.mod_eq_of_lt h2]
  have : (v0 + 2 ^ 64 * (v1 + 2 ^ 64 * v2)) * 2 ^ s =
      v0 * 2 ^ s + 2 ^ 64 * (v1 * 2 ^ s) + 2 ^ 128 * (v2 * 2 ^ s) := by ring
  rw [this]
  generalize v0 * 2 ^ s = P0 at e0 ⊢
  generalize v1 * 2 ^ s = P1 at e1 ⊢
  omega

/-- A word of a funnel shift left by `S` as the code computes it: the bits from the word below
shifted right by 1 and then by the complement of `S`. -/
theorem funnel_shl_val (a b S : BitVec 64) (hS : S.toNat < 64) :
    ((a <<< (S.toNat % 64)) ||| ((b >>> 1) >>> ((S ^^^ 18446744073709551615#64).toNat % 64))).toNat =
      a.toNat * 2 ^ S.toNat % 2 ^ 64 + b.toNat / 2 ^ (64 - S.toNat) := by
  rw [toNat_xor_allOnes_mod_64, Nat.mod_eq_of_lt hS, ushiftRight_one_ushiftRight b _ hS,
    toNat_shl_or_shr a b _ hS]

/-- A word of a funnel shift right by `S` as the code computes it: the bits from the word above
shifted left by 1 and then by the complement of `S`. -/
theorem funnel_shr_val (a b S : BitVec 64) (hS : S.toNat < 64) :
    (((b <<< 1) <<< ((S ^^^ 18446744073709551615#64).toNat % 64)) ||| (a >>> (S.toNat % 64))).toNat =
      b.toNat * 2 ^ (64 - S.toNat) % 2 ^ 64 + a.toNat / 2 ^ S.toNat := by
  rw [toNat_xor_allOnes_mod_64, Nat.mod_eq_of_lt hS, shiftLeft_one_shiftLeft b _ hS,
    toNat_shl_or_shr' a b _ hS]

/-- The words of the divisor of 4 words shifted left by `s`, with the top bits of each word in the
next one, and no bits out of the top word. -/
theorem norm4_val (v0 v1 v2 v3 s : Nat) (hs : s < 64) (h3 : v3 * 2 ^ s < 2 ^ 64) :
    v0 * 2 ^ s % 2 ^ 64 + 2 ^ 64 * ((v1 * 2 ^ s % 2 ^ 64 + v0 / 2 ^ (64 - s)) +
      2 ^ 64 * ((v2 * 2 ^ s % 2 ^ 64 + v1 / 2 ^ (64 - s)) +
        2 ^ 64 * (v3 * 2 ^ s % 2 ^ 64 + v2 / 2 ^ (64 - s)))) =
    (v0 + 2 ^ 64 * (v1 + 2 ^ 64 * (v2 + 2 ^ 64 * v3))) * 2 ^ s := by
  have e0 := mul_two_pow_split v0 s hs
  have e1 := mul_two_pow_split v1 s hs
  have e2 := mul_two_pow_split v2 s hs
  rw [Nat.mod_eq_of_lt h3]
  have : (v0 + 2 ^ 64 * (v1 + 2 ^ 64 * (v2 + 2 ^ 64 * v3))) * 2 ^ s =
      v0 * 2 ^ s + 2 ^ 64 * (v1 * 2 ^ s) + 2 ^ 128 * (v2 * 2 ^ s) + 2 ^ 192 * (v3 * 2 ^ s) := by
    ring
  rw [this]
  generalize v0 * 2 ^ s = P0 at e0 ⊢
  generalize v1 * 2 ^ s = P1 at e1 ⊢
  generalize v2 * 2 ^ s = P2 at e2 ⊢
  omega

end IntxRV

namespace IntxRV.Api
open IntxRV IntxRV.Gen

section
open Lean Meta Elab Tactic

/-- Substitutes the names `w` of the run with their values `v` (`Defn w v`), from the last one.
`subst_vars` also tries every other equation of the context, which is slow in a large one. -/
elab "rv_subst" : tactic => withMainContext do
  let defs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if !d.isImplementationDetail && d.type.isAppOfArity ``Defn 2 then acc.push d.fvarId else acc
  for fv in defs.reverse do
    let g ← getMainGoal
    let g' ← g.withContext do
      let d ← fv.getDecl
      let args := d.type.getAppArgs
      let g1 ← g.replaceLocalDeclDefEq fv (← mkEq args[0]! args[1]!)
      Lean.Meta.subst g1 fv
    replaceMainGoal [g']

end

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

/-- The low `k` words of a number less than `2^(64 k)`. -/
theorem lo_of_lt {W lo hi k : Nat} (h : W = lo + 2 ^ (64 * k) * hi) (hW : W < 2 ^ (64 * k)) :
    lo = W := by
  have : hi = 0 := by
    rcases Nat.eq_zero_or_pos hi with h0 | h0
    · exact h0
    · have : 2 ^ (64 * k) ≤ 2 ^ (64 * k) * hi := Nat.le_mul_of_pos_right _ h0
      omega
  subst this; omega

/-- The table of the reciprocal after a change of the memory outside it. -/
theorem holdsData_of_unchangedExcept2 {m m' : Mem} {a b : BitVec 64} {la lb : Nat}
    (h : UnchangedExcept2 m m' a la b lb) :
    ∀ (data : List (BitVec 64)) (T : BitVec 64), T.toNat + 8 * data.length ≤ 2 ^ 64 →
      (a.toNat + la ≤ T.toNat ∨ T.toNat + 8 * data.length ≤ a.toNat) →
      (b.toNat + lb ≤ T.toNat ∨ T.toNat + 8 * data.length ≤ b.toNat) →
      HoldsData m T data → HoldsData m' T data
  | [], _, _, _, _, _ => trivial
  | w :: ws, T, hT, ha, hb, ⟨hw, hws⟩ => by
    simp only [List.length_cons] at hT ha hb
    refine ⟨?_, ?_⟩
    · rw [memWord_of_unchangedExcept2 h T.toNat (by omega) (by omega)]; exact hw
    · cases ws with
      | nil => trivial
      | cons w' ws' =>
        simp only [List.length_cons] at hT ha hb ⊢
        have h8 : (T + 8).toNat = T.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
        exact holdsData_of_unchangedExcept2 h (w' :: ws') (T + 8)
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) hws

/-- The bytes of a store of 0. -/
theorem getElem?_memStore_zero (m : Mem) (c k : Nat) (h : c ≤ k ∧ k < c + 8) :
    (memStore m c 0#64)[k]? = some 0#8 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < 8 ∧ k = c + i := ⟨k - c, by omega, by omega⟩
  simp only [memStore, Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  interval_cases i <;> simp

/-- A store of 0 in the bytes that `memset()` zeroed. -/
theorem unchangedExcept_memFill_memStore_zero {m' m5 : Mem} {a : BitVec 64} {n : Nat}
    {R : BitVec 64} {lr : Nat} (h : UnchangedExcept (IntxRV.memFill m' a.toNat 0#8 n) m5 R lr)
    (c : Nat) (hc : a.toNat ≤ c ∧ c + 8 ≤ a.toNat + n) :
    UnchangedExcept (IntxRV.memFill m' a.toNat 0#8 n) (memStore m5 c 0#64) R lr := by
  intro k hk
  by_cases hkc : c ≤ k ∧ k < c + 8
  · rw [getElem?_memStore_zero _ _ _ hkc, getElem?_memFill, if_pos (by omega)]
  · rw [getElem?_memStore_of_ne _ _ _ _ (by omega)]; exact h k hk

/-- The changes in the bytes at `b` and `c` are in the bytes at `B`. -/
theorem unchangedExcept2_of_3 {m m' : Mem} {a b c : BitVec 64} {la lb lc : Nat} (B : BitVec 64)
    (LB : Nat) (h : UnchangedExcept3 m m' a la b lb c lc)
    (hb : B.toNat ≤ b.toNat ∧ b.toNat + lb ≤ B.toNat + LB)
    (hc : B.toNat ≤ c.toNat ∧ c.toNat + lc ≤ B.toNat + LB) : UnchangedExcept2 m m' a la B LB :=
  fun k ha hB => h k ha (by omega) (by omega)

/-- A change in the bytes at `R` in the bytes at `B`, and then in the bytes at `A` and `B`. -/
theorem unchangedExcept2_comp {m0 m1 m2 : Mem} {R A B : BitVec 64} {lr la lb : Nat}
    (h1 : UnchangedExcept m0 m1 R lr) (hR : B.toNat ≤ R.toNat ∧ R.toNat + lr ≤ B.toNat + lb)
    (h2 : UnchangedExcept2 m1 m2 A la B lb) : UnchangedExcept2 m0 m2 A la B lb :=
  fun k ha hb => (h2 k ha hb).trans (h1 k (by omega))

/-- The bound of the words of u by its top significant word `mm - 1`. -/
theorem words_top_bound (m : Mem) (u : BitVec 64) (mm : Nat) (h1 : 1 ≤ mm) (h8 : mm ≤ 8)
    (hum : words m u 8 < 2 ^ (64 * mm)) :
    words m u 8 < ((memWord m (u + BitVec.ofNat 64 (8 * (mm - 1))).toNat).toNat + 1) *
      2 ^ (64 * (mm - 1)) := by
  have hs := words_split m (mm - 1) (8 - (mm - 1)) u
  rw [show mm - 1 + (8 - (mm - 1)) = 8 by omega] at hs
  obtain ⟨k, hk⟩ : ∃ k, 8 - (mm - 1) = k + 1 := ⟨7 - (mm - 1), by omega⟩
  have hW : words m (u + BitVec.ofNat 64 (8 * (mm - 1))) (k + 1) =
      (memWord m (u + BitVec.ofNat 64 (8 * (mm - 1))).toNat).toNat +
        2 ^ 64 * words m (u + BitVec.ofNat 64 (8 * (mm - 1)) + 8) k := rfl
  rw [hk, hW] at hs
  have hlo := words_lt m (mm - 1) u
  have hP : 2 ^ (64 * mm) = 2 ^ (64 * (mm - 1)) * 2 ^ 64 := by
    rw [← pow_add]; congr 1; omega
  generalize words m (u + BitVec.ofNat 64 (8 * (mm - 1)) + 8) k = R at hs
  generalize (memWord m (u + BitVec.ofNat 64 (8 * (mm - 1))).toNat).toNat = a at hs ⊢
  generalize 2 ^ (64 * (mm - 1)) = P at hs hlo hP ⊢
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · rw [hs]; nlinarith
  · have : P * 2 ^ 64 ≤ P * (a + 2 ^ 64 * R) := Nat.mul_le_mul_left _ (by nlinarith)
    omega

/-- The normalized divisor is below `2^(64 (k + 1))`: its top word `b` shifted left by `s` fits
in a word. -/
theorem norm_top_lt {V b s k : Nat} (hV : V < (b + 1) * 2 ^ (64 * k)) (hb : b * 2 ^ s < 2 ^ 64)
    (hs : s < 64) : V * 2 ^ s < 2 ^ (64 * (k + 1)) := by
  have e : (2 : Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  have hb' : b + 1 ≤ 2 ^ (64 - s) := by
    rw [e] at hb; exact Nat.lt_of_mul_lt_mul_right hb
  calc V * 2 ^ s < (b + 1) * 2 ^ (64 * k) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hV (by positivity)
    _ ≤ 2 ^ (64 - s) * 2 ^ (64 * k) * 2 ^ s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb')
    _ = 2 ^ (64 * (k + 1)) := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- The count of the words to divide: `mm` and the word with the bits shifted out of the top. -/
theorem num_toNat (mm : Nat) (hmm : mm < 2 ^ 63) (a b : BitVec 64) :
    (BitVec.ofNat 64 mm + ((if a < b then 1#64 else 0#64) ^^^ 1#64)).toNat =
      mm + if b.toNat ≤ a.toNat then 1 else 0 := by
  by_cases hab : a < b
  · rw [if_pos hab, if_neg (by rw [BitVec.lt_def] at hab; omega),
      show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat,
      Nat.add_zero]
    omega
  · rw [if_neg hab, if_pos (by rw [BitVec.lt_def] at hab; omega),
      show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]; omega

/-- The words of a buffer are 0 if each word is. -/
theorem words_eq_zero (m : Mem) : ∀ (n : Nat) (a : BitVec 64),
    (∀ i < n, memWord m (a + BitVec.ofNat 64 (8 * i)).toNat = 0#64) → words m a n = 0
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega)
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [words, h0, words_eq_zero m n (a + 8) fun i hi => by
      rw [BitVec.add_assoc, show (8 : BitVec 64) + BitVec.ofNat 64 (8 * i) =
        BitVec.ofNat 64 (8 * (i + 1)) by apply BitVec.eq_of_toNat_eq; simp; omega]
      exact h (i + 1) (by omega)]
    rfl

/-- The words of u below `2^(64 mm)` if its words from `mm` are 0. -/
theorem words8_lt_of_zero (m : Mem) (u : BitVec 64) (mm : Nat) (hmm : mm ≤ 8)
    (h : ∀ i, mm ≤ i → i < 8 → memWord m (u + BitVec.ofNat 64 (8 * i)).toNat = 0#64) :
    words m u 8 < 2 ^ (64 * mm) := by
  have hs := words_split m mm (8 - mm) u
  rw [show mm + (8 - mm) = 8 by omega] at hs
  rw [hs, words_eq_zero m (8 - mm) _ fun i hi => by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * mm) + BitVec.ofNat 64 (8 * i) =
      BitVec.ofNat 64 (8 * (mm + i)) by apply BitVec.eq_of_toNat_eq; simp; omega]
    exact h (mm + i) (by omega) (by omega), Nat.mul_zero, Nat.add_zero]
  exact words_lt _ _ _

/-- The words of v are at least their word `n - 1` times `2^(64 (n - 1))`. -/
theorem words4_ge_top (m : Mem) (v : BitVec 64) (n : Nat) (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    (memWord m (v + BitVec.ofNat 64 (8 * (n - 1))).toNat).toNat * 2 ^ (64 * (n - 1)) ≤
      words m v 4 := by
  have hs := words_split m (n - 1) (4 - (n - 1)) v
  rw [show n - 1 + (4 - (n - 1)) = 4 by omega] at hs
  obtain ⟨k, hk⟩ : ∃ k, 4 - (n - 1) = k + 1 := ⟨3 - (n - 1), by omega⟩
  rw [hk] at hs
  have hW : words m (v + BitVec.ofNat 64 (8 * (n - 1))) (k + 1) =
      (memWord m (v + BitVec.ofNat 64 (8 * (n - 1))).toNat).toNat +
        2 ^ 64 * words m (v + BitVec.ofNat 64 (8 * (n - 1)) + 8) k := rfl
  rw [hs, hW]
  generalize (memWord m (v + BitVec.ofNat 64 (8 * (n - 1))).toNat).toNat = b
  generalize 2 ^ (64 * (n - 1)) = P
  calc b * P = P * b := Nat.mul_comm _ _
    _ ≤ P * (b + 2 ^ 64 * words m (v + BitVec.ofNat 64 (8 * (n - 1)) + 8) k) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ ≤ _ := Nat.le_add_left _ _

end IntxRV.Api
