import Projections.DilateManySets

/-!
# Applying the bound for shorter coefficients

The `Many.entropy` theorem in *Sharp leading exponents for sums of
dilates* already includes an independent background copy of the input
law. Here the main length is k and the two short rows have at most
ceil(6 k^(1-η)) + 2 bits.
-/

namespace Reduction

open Real Projections.Dilate Projections.Dilate.Many Projections.Dilate.Dist

variable {G : Type} [AddCommGroup G]

private lemma strict_bits {a : ℤ} {b : ℕ} (h : |a| < (2:ℤ)^b) :
    a.natAbs < 2^b := by
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- A single multiplier up to the square of the coefficient range.
The strict bit condition uses one extra bit at the endpoints. -/
theorem single (P : Projections.Dilate.Dist G) {k : ℕ} (hk : 0 < k)
    (a : ℤ) (ha : |a| ≤ ((2:ℤ)^k)^2) :
    (P.cv (P.sc a)).H - P.H ≤ 1000*k*d P P := by
  have hbits : fits (k * 2 + 1) [a] := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    apply strict_bits
    rw [pow_succ, pow_mul]
    exact ha.trans_lt (by linarith only [show 0 < ((2:ℤ)^k)^2 by positivity])
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h := Many.entropy P [a] hbits (j := 0) (by simp) h2
  rw [roll, roll, cv_comm, List.length_singleton] at h
  have hbud : budget 1 (k * 2 + 1) 0 (log 2) ≤ 1000 * k := by
    rw [budget, exp_log (by norm_num)]
    have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    simp only [mul_zero, zero_div, zero_add]
    linarith only [h1]
  linarith only [h, mul_le_mul_of_nonneg_right hbud (d_nonneg P P)]

private lemma short_parameters {k : ℕ} (hk : 0 < k)
    {η : ℝ} (he : 0 < η) (he1 : η ≤ 1) :
    ∃ j : ℕ, k ≤ 2 ^ j ∧ ∃ x : ℝ, 0 < x ∧
      budget k (⌈6*(k:ℝ)^((1:ℝ)-η)⌉₊ + 2) j x ≤ (10000/η)*k := by
  let s := 2 * (k : ℝ)
  let b := (k:ℝ)^((1:ℝ)-η)
  let r := ⌈6 * b⌉₊ + 2
  let j := ⌈log s / log 2⌉₊
  let x := log s * (η / 2)
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : 2 ≤ s := by unfold s; linarith only [h1]
  have hs1 : 1 ≤ s := by linarith only [hs]
  have hsp : 0 < s := by linarith only [hs]
  have h2 : (1:ℝ) / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith only [h]
  have h2p : 0 < log 2 := by linarith only [h2]
  have hl := log_le_log (by norm_num) hs
  have hlp := h2p.trans_le hl
  have hx : 0 < x := by unfold x; positivity
  have hj : k ≤ 2 ^ j := by
    have hj' : log s / log 2 ≤ (j:ℝ) := Nat.le_ceil _
    have hle : s ≤ (2:ℝ) ^ j := by
      apply (log_le_log_iff hsp (by positivity)).mp
      rw [log_pow]
      exact (div_le_iff₀ h2p).mp hj'
    have hk' : (k:ℝ) ≤ s := by unfold s; linarith only [h1]
    exact_mod_cast hk'.trans hle
  refine ⟨j, hj, x, hx, ?_⟩
  have hjlog : (j:ℝ) ≤ 4 * log s := by
    have hceil : (j:ℝ) < log s / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv : log s / log 2 ≤ 2 * log s := by
      rw [div_le_iff₀ h2p]
      linarith only [mul_le_mul_of_nonneg_left h2 hlp.le]
    linarith only [hceil, hdiv, hl, h2]
  have hjx : 3 * k * j / x ≤ 24 * k / η := by
    rw [div_le_div_iff₀ hx he]
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hjlog
      (show 0 ≤ (k:ℝ) * η by positivity)]
  have hjexp : (j:ℝ) * exp x ≤ 16 * k := by
    have hroot : (j:ℝ) ≤ 8 * s ^ ((1:ℝ) / 2) := by
      linarith only [hjlog, log_le_rpow_div hsp.le (show (0:ℝ) < 1 / 2 by norm_num)]
    have hex : exp x = s ^ (η / 2) := (rpow_def_of_pos hsp _).symm
    rw [hex]
    calc
      _ ≤ 8 * s ^ ((1:ℝ) / 2) * s ^ ((1:ℝ) / 2) :=
        mul_le_mul hroot (rpow_le_rpow_of_exponent_le hs1 (by linarith only [he1]))
          (by positivity) (by positivity)
      _ = 16 * k := by
        rw [mul_assoc, ← rpow_add hsp, show (1:ℝ)/2 + 1/2 = 1 by norm_num, rpow_one]
        unfold s
        ring
  have hrexp : (r:ℝ) * exp x ≤ 18 * k := by
    have hb : 1 ≤ b := one_le_rpow h1 (sub_nonneg.mpr he1)
    have hr : (r:ℝ) ≤ 9 * b := by
      have hceil : (↑⌈6 * b⌉₊ : ℝ) < 6 * b + 1 :=
        Nat.ceil_lt_add_one (by linarith only [hb])
      unfold r
      push_cast
      linarith only [hceil, hb]
    have hble : b ≤ s ^ ((1:ℝ) - η) :=
      rpow_le_rpow (by positivity) (by unfold s; linarith only [h1]) (sub_nonneg.mpr he1)
    have hex : exp x ≤ s ^ η := by
      rw [show exp x = s ^ (η / 2) from (rpow_def_of_pos hsp _).symm]
      exact rpow_le_rpow_of_exponent_le hs1 (by linarith only [he])
    calc
      _ ≤ 9 * s ^ ((1:ℝ) - η) * s ^ η :=
        mul_le_mul (hr.trans (mul_le_mul_of_nonneg_left hble (by norm_num))) hex
          (exp_pos _).le (by positivity)
      _ = 18 * k := by
        rw [mul_assoc, ← rpow_add hsp, sub_add_cancel, rpow_one]
        unfold s
        ring
  change budget k r j x ≤ _
  rw [budget]
  calc
    _ ≤ 892 * k + 24 * k / η := by linarith only [hjx, hjexp, hrexp]
    _ ≤ 10000 / η * k := by
      rw [div_mul_eq_mul_div, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ he]
      linarith only [h1, mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg k : (0:ℝ) ≤ _)]

/-- A shorter row, with an independent background already included. -/
theorem short (P : Projections.Dilate.Dist G) (w : List ℤ)
    {k : ℕ} (hk : 0 < k) (hw : w.length = k) {η : ℝ} (he : 0 < η) (he1 : η ≤ 1)
    (hb : ∀ a ∈ w, |a| ≤ (2:ℤ)^⌈6*(k:ℝ)^((1:ℝ)-η)⌉₊ + 2) :
    (roll P P w).H - P.H ≤ (10000/η)*k*d P P := by
  let r := ⌈6*(k:ℝ)^((1:ℝ)-η)⌉₊
  have hbits : fits (r+2) w := by
    intro a ha
    apply strict_bits
    refine (hb a ha).trans_lt ?_
    change (2:ℤ)^r + 2 < 2^(r+2)
    rw [pow_add]
    linarith only [show 1 ≤ (2:ℤ)^r from one_le_pow₀ (by norm_num)]
  obtain ⟨j, hj, x, hx, hbud⟩ := short_parameters hk he he1
  have h := Many.entropy P w hbits (hw.trans_le hj) hx
  rw [hw] at h
  exact (sub_le_iff_le_add'.mpr h).trans (mul_le_mul_of_nonneg_right hbud (d_nonneg P P))

end Reduction
