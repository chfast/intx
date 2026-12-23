import Intx.Proofs.Word
set_option warningAsError true
/-!
# Proofs: the word-array helpers

What `add()`, `submul()`, `shl()` and `shr()` of `Intx.Model` compute, as numbers.
-/

namespace Intx.Model

theorem val_take_succ (l : List Word) (k : Nat) (h : k < l.length) :
    val (l.take (k + 1)) = val (l.take k) + 2 ^ (64 * k) * l[k].toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, val_append,
    List.length_take, Nat.min_eq_left (by omega)]
  simp

theorem val_take_succ' {n : Nat} (v : Vector Word n) (k : Nat) (h : k < n) :
    val (v.toList.take (k + 1)) = val (v.toList.take k) + 2 ^ (64 * k) * v[k].toNat := by
  rw [val_take_succ v.toList k (by simpa using h), Vector.getElem_toList]

theorem take_toList_self {n : Nat} (v : Vector Word n) : v.toList.take n = v.toList :=
  List.take_of_length_le (by simp)

theorem add_spec {n : Nat} (x y : Vector Word n) (h : 2 ≤ n) :
    val (add x y h).1.toList + 2 ^ (64 * n) * (add x y h).2.toNat =
      val x.toList + val y.toList := by
  unfold add
  refine forIn'_rco0_id
    (P := fun (v : Vector Word n × Bool) =>
      val v.1.toList + 2 ^ (64 * n) * v.2.toNat = val x.toList + val y.toList)
    (fun k (b : Vector Word n × Bool) =>
      val b.1.toList + 2 ^ (64 * k) * b.2.toNat = val x.toList + val (y.toList.take k) ∧
      ∀ i (hi : i < n), k ≤ i → b.1[i] = x[i])
    ⟨by simp, fun i hi _ => rfl⟩ ?_ ?_
  · intro k b hk hm ⟨hv, hx⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · have hs := val_toList_set b.1 k (addc b.1[k] y[k] b.2).1 hk
      have ha := addc_spec b.1[k] y[k] b.2
      have ha' := congrArg (fun t => 2 ^ (64 * k) * t) ha
      simp only [Nat.mul_add] at ha'
      rw [Nat.mul_succ, pow_add, val_take_succ' y k hk]
      linarith [hx k hk le_rfl]
    · intro i hi hki
      rw [Vector.getElem_set, if_neg (by omega)]
      exact hx i hi (by omega)
  · intro b ⟨hv, _⟩
    rw [take_toList_self] at hv
    simpa using hv

theorem submul_spec {n : Nat} (x y : Vector Word n) (m : Word) (h : 0 < n) :
    val (submul x y m h).1.toList + m.toNat * val y.toList =
      val x.toList + 2 ^ (64 * n) * (submul x y m h).2.toNat := by
  unfold submul
  refine forIn'_rco0_id
    (P := fun (v : Vector Word n × Word) =>
      val v.1.toList + m.toNat * val y.toList = val x.toList + 2 ^ (64 * n) * v.2.toNat)
    (fun k (b : Vector Word n × Word × Bool) =>
      val b.1.toList + m.toNat * val (y.toList.take k) =
        val x.toList + 2 ^ (64 * k) * (b.2.1.toNat + b.2.2.toNat) ∧
      b.2.1.toNat ≤ 2 ^ 64 - 2 ∧
      ∀ i (hi : i < n), k ≤ i → b.1[i] = x[i])
    ⟨by simp, by simp, fun i hi _ => rfl⟩ ?_ ?_
  · intro k b hk hm ⟨hv, hkw, hx⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [U128.getElem_zero, U128.getElem_one]
      have hp := mac_toNat 0 y[k] m b.2.1
      have hpl := (mac 0 y[k] m b.2.1).lo.toNat_lt
      simp only [U128.toNat, UInt64.toNat_zero, Nat.add_zero] at hp
      have hs := subc_spec x[k] (mac 0 y[k] m b.2.1).lo b.2.2
      have hr := val_toList_set b.1 k (subc x[k] (mac 0 y[k] m b.2.1).lo b.2.2).1 hk
      have hs' := congrArg (fun t => 2 ^ (64 * k) * t) hs
      have hp' := congrArg (fun t => 2 ^ (64 * k) * t) hp
      simp only [Nat.mul_add] at hs' hp'
      rw [Nat.mul_succ, pow_add, val_take_succ' y k hk]
      have hxk := hx k hk le_rfl
      rw [hxk] at hr
      nlinarith
    · simp only [U128.getElem_one]
      have hp := mac_toNat 0 y[k] m b.2.1
      simp only [U128.toNat, UInt64.toNat_zero, Nat.add_zero] at hp
      have hy := y[k].toNat_lt
      have hm := m.toNat_lt
      have hym : y[k].toNat * m.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · intro i hi hki
      rw [Vector.getElem_set, if_neg (by omega)]
      exact hx i hi (by omega)
  · intro b ⟨hv, hkw, _⟩
    rw [take_toList_self] at hv
    have hb := Bool.toNat_le b.2.2
    have : (b.2.1 + if b.2.2 = true then 1 else 0).toNat = b.2.1.toNat + b.2.2.toNat := by
      rw [UInt64.toNat_add, toNat_ite_bool, Nat.mod_eq_of_lt (by omega)]
    show val b.1.toList + m.toNat * val y.toList =
      val x.toList + 2 ^ (64 * n) * (b.2.1 + if b.2.2 = true then 1 else 0).toNat
    rw [this]
    exact hv

/-! ## The shifts -/

/-- The word `i` of `X * 2 ^ s`: the words `i` and `i - 1` of `X` funnel-shifted. -/
theorem shl_word (X i s : Nat) (hs : s < 64) (hi : 1 ≤ i) :
    X * 2 ^ s / 2 ^ (64 * i) % 2 ^ 64 =
      X / 2 ^ (64 * i) % 2 ^ 64 * 2 ^ s % 2 ^ 64 + X / 2 ^ (64 * (i - 1)) % 2 ^ 64 / 2 ^ (64 - s) := by
  have e64 : (2 : Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
  have hb : X / 2 ^ (64 * (i - 1)) % 2 ^ 64 / 2 ^ (64 - s) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← e64]; exact Nat.mod_lt _ (by positivity)
  rw [e64, Nat.mul_comm (X / 2 ^ (64 * i) % (2 ^ s * 2 ^ (64 - s))), Nat.mul_mod_mul_left, ← e64,
    Nat.two_pow_add_eq_or_of_lt hb]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_mul]
  by_cases h1 : b < 64 <;> by_cases h2 : s ≤ b <;> simp [h1, h2]
  · rw [decide_eq_true (by omega : s ≤ b + 64 * i), decide_eq_true (by omega : b - s < 64 - s),
      decide_eq_true (by omega : b - s < 64), decide_eq_false (by omega : ¬b + (64 - s) < 64),
      show b + 64 * i - s = b - s + 64 * i by omega]
    simp
  · rw [decide_eq_true (by omega : s ≤ b + 64 * i), decide_eq_true (by omega : b + (64 - s) < 64),
      show b + (64 - s) + 64 * (i - 1) = b + 64 * i - s by omega]
  · exact ⟨fun h => by omega, fun h => by omega⟩
  · intro h; omega

/-- The word `i` of `X / 2 ^ s`: the words `i + 1` and `i` of `X` funnel-shifted. -/
theorem shr_word (X i s : Nat) (hs : s < 64) :
    X / 2 ^ s / 2 ^ (64 * i) % 2 ^ 64 =
      X / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ s + X / 2 ^ (64 * (i + 1)) % 2 ^ 64 * 2 ^ (64 - s) % 2 ^ 64 := by
  have e64 : (2 : Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  have hb : X / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ s < 2 ^ (64 - s) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← e64]; exact Nat.mod_lt _ (by positivity)
  rw [e64, Nat.mul_comm (X / 2 ^ (64 * (i + 1)) % (2 ^ (64 - s) * 2 ^ s)), Nat.mul_mod_mul_left, ← e64,
    Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hb]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_mul]
  by_cases h1 : b < 64 <;> by_cases h2 : b + s < 64 <;> simp [h1, h2]
  · rw [decide_eq_false (by omega : ¬64 ≤ b + s), show b + 64 * i + s = b + s + 64 * i by omega]
    simp
  · rw [decide_eq_true (by omega : 64 ≤ b + s), decide_eq_true (by omega : b - (64 - s) < s),
      decide_eq_true (by omega : b - (64 - s) < 64),
      show b - (64 - s) + 64 * (i + 1) = b + 64 * i + s by omega]
    simp
  · omega
  · intro h3 h4; omega

theorem shl_getElem {n : Nat} (rn : Nat) (x : Vector Word n) (s : Fin 64)
    (hr : rn = n ∨ rn = n + 1) (t : Nat) (ht : t < rn) :
    (shl rn x s hr)[t] =
      fshl (if h : t < n then x[t] else 0) (if h : 0 < t then x[t - 1] else 0) s := by
  revert t
  unfold shl
  dsimp only
  refine forIn'_rco0_id (P := fun (v : Vector Word rn) => ∀ t (ht : t < rn), v[t] =
      fshl (if h : t < n then x[t] else 0) (if h : 0 < t then x[t - 1] else 0) s)
    (fun j (b : Vector Word rn × Word) =>
      (∀ t (ht : t < rn), t < j → (h : t < n) →
        b.1[t] = fshl x[t] (if h : 0 < t then x[t - 1] else 0) s) ∧
      (∀ hj : j ≤ n, b.2 = if h : 0 < j then x[j - 1] else 0))
    ⟨fun t ht h1 => by omega, fun _ => by simp⟩ ?_ ?_
  · intro j b hj hm ⟨hI, hL⟩
    refine ⟨_, rfl, fun t ht h1 h2 => ?_, fun _ => by simp⟩
    dsimp only
    rw [Vector.getElem_set]
    by_cases he : j = t
    · subst he
      rw [if_pos rfl, hL (by omega)]
    · rw [if_neg he]
      exact hI t ht (by omega) h2
  · intro b ⟨hI, hL⟩ t ht
    have hL := hL (Nat.le_refl n)
    split <;> rename_i hrn
    · show (b.1.set n (fshl 0 b.2 s) (by omega))[t] = _
      rw [Vector.getElem_set]
      by_cases h1 : n = t
      · subst h1
        rw [if_pos rfl, hL, dif_neg (Nat.lt_irrefl n)]
      · have h2 : t < n := by omega
        rw [if_neg h1, dif_pos h2]
        exact hI t ht h2 h2
    · have h2 : t < n := by omega
      show b.1[t] = _
      rw [dif_pos h2]
      exact hI t ht h2 h2

theorem shl_spec {n : Nat} (rn : Nat) (x : Vector Word n) (s : Fin 64)
    (hr : rn = n ∨ rn = n + 1) :
    val (shl rn x s hr).toList = val x.toList * 2 ^ s.val % 2 ^ (64 * rn) := by
  apply val_toList_eq_of_getElem
  intro t ht
  have hs := s.isLt
  have hX := val_toList_lt x
  have hw : (if h : t < n then x[t] else 0).toNat = val x.toList / 2 ^ (64 * t) % 2 ^ 64 := by
    split_ifs with h
    · exact getElem_toNat' x t h
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))]
      rfl
  rw [shl_getElem, toNat_fshl, hw]
  split_ifs with h0
  · rw [shl_word _ _ _ hs h0, getElem_toNat' x (t - 1) (by omega)]
  · obtain rfl : t = 0 := by omega
    simp [Nat.mod_mul_mod]

theorem shr_getElem {n : Nat} (x : Vector Word n) (s : Fin 64) (t : Nat) (ht : t < n) :
    (shr x s)[t] = if h : t + 1 < n then fshr x[t + 1] x[t] s else x[n - 1] >>> s.val.toUInt64 := by
  have hn : n ≠ 0 := by omega
  revert t
  unfold shr
  simp only [dif_pos hn]
  refine forIn'_rco_id (P := fun (v : Vector Word n) => ∀ t (ht : t < n), v[t] =
      if h : t + 1 < n then fshr x[t + 1] x[t] s else x[n - 1] >>> s.val.toUInt64)
    (fun j (r : Vector Word n) => ∀ t (ht : t < n), t < j → (h : t + 1 < n) →
      r[t] = fshr x[t + 1] x[t] s)
    (fun t ht h1 h2 => by omega) ?_ ?_
  · intro j r hj hm hI
    refine ⟨_, rfl, fun t ht h1 h2 => ?_⟩
    rw [Vector.getElem_set]
    split_ifs with he
    · have : t = j := by omega
      subst this
      simp only [show 1 + t = t + 1 by omega, Nat.add_sub_cancel]
    · exact hI t ht (by omega) h2
  · intro r hI t ht
    show (r.set (n - 1) (x[n - 1] >>> s.val.toUInt64) (by omega))[t] = _
    rw [Vector.getElem_set]
    split_ifs with h1 h2 h2
    · omega
    · subst h1; rfl
    · exact hI t ht (by omega) h2
    · omega

theorem shr_spec {n : Nat} (x : Vector Word n) (s : Fin 64) :
    val (shr x s).toList = val x.toList / 2 ^ s.val := by
  have hX := val_toList_lt x
  have hd : val x.toList / 2 ^ s.val < 2 ^ (64 * n) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hX
  rw [val_toList_eq_of_getElem (shr x s) (val x.toList / 2 ^ s.val), Nat.mod_eq_of_lt hd]
  intro t ht
  have hs := s.isLt
  rw [shr_getElem, shr_word _ _ _ hs]
  split_ifs with h1
  · rw [toNat_fshr, getElem_toNat' x t ht, getElem_toNat' x (t + 1) h1]
  · have ht' : t = n - 1 := by omega
    subst ht'
    have h0' : val x.toList / 2 ^ (64 * (n - 1 + 1)) = 0 :=
      Nat.div_eq_of_lt (by rw [show n - 1 + 1 = n by omega]; exact hX)
    rw [UInt64.toNat_shiftRight, getElem_toNat' x (n - 1) ht, h0']
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.zero_mod,
      Nat.zero_mul, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (show s.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s.val < 64 by omega)]

end Intx.Model
