import Reduction.Extract

/-! Two consequences of counting extensions of a common suffix. -/

namespace Reduction

open Finset Real
open scoped Classical

private lemma select_log (F : Finset (List ℤ)) (h : List ℤ → ℝ)
    {k t : ℕ} {u T r : ℝ} (hk : 0 < k) (hu : 0 ≤ u)
    (h0 : h [] = 0) (hmono : ∀ a l, h l ≤ h (a :: l))
    (hF : ∀ w ∈ F, w.length = k ∧ (∀ a ∈ w, 0 ≤ a ∧ a < (2:ℤ)^k) ∧ h w ≤ ↑k * u)
    (ht : t < k) (hT : 0 ≤ T) (hbudget : (↑t + 1) * T > ↑k * u ∨ u = 0)
    (hcount : (2 : ℝ) ^ r ≤ F.card) :
    ∃ l : List ℤ, h l ≤ ↑k * u ∧ ∃ B : Finset ℤ,
      (∀ b ∈ B, 0 ≤ b ∧ b < (2:ℤ)^k) ∧ (∀ a ∈ B, h (a :: l) - h l ≤ T) ∧
      0 < (B.card : ℝ) ∧ 0 ≤ log B.card ∧ log B.card ≤ k * log 2 ∧
      r * log 2 ≤ k * log 2 + t * (k * log 2) + ((k:ℝ) - t) * log B.card := by
  let S := Ico (0:ℤ) (2^k)
  have hS : (S.card : ℝ) = 2 ^ k := by
    simp [S, Int.card_Ico]
    rw [show (2:ℤ)^k = ↑((2:ℕ)^k) by norm_cast, Int.toNat_natCast]
    norm_cast
  have hp : 0 < (2 : ℝ) ^ r := by positivity
  have hne := card_pos.mp (Nat.cast_pos.mp (hp.trans_le hcount))
  obtain ⟨l, hl, B, hBS, hb, hstep, hs⟩ :=
    extract S F h hk ht hu hT hbudget h0 hmono hne (by simpa [S] using hF)
  have hbp : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hb
  refine ⟨l, hl, B, fun b h => mem_Ico.mp (hBS h), hstep, hbp,
    log_nonneg (by exact_mod_cast card_pos.mpr hb), ?_, ?_⟩
  · rw [← log_pow]
    exact log_le_log hbp ((Nat.cast_le.mpr (card_le_card hBS)).trans_eq hS)
  · rw [hS] at hs
    have hlog := log_le_log hp (hcount.trans hs)
    rw [log_rpow (by norm_num), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
      Nat.cast_sub ht.le] at hlog
    exact hlog

/-- A positive rate gives a power-sized alphabet at cost at most 4u/c. -/
theorem select_rate (F : Finset (List ℤ)) (h : List ℤ → ℝ)
    {k : ℕ} {u : ℝ} (hk : 0 < k) (hu : 0 ≤ u)
    (h0 : h [] = 0) (hmono : ∀ a l, h l ≤ h (a :: l))
    (hF : ∀ w ∈ F, w.length = k ∧ (∀ a ∈ w, 0 ≤ a ∧ a < (2:ℤ)^k) ∧ h w ≤ ↑k * u)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hlarge : 8 ≤ c * k)
    (hcount : (2:ℝ) ^ (c * (k:ℝ)^2) ≤ F.card) :
    ∃ l : List ℤ, h l ≤ ↑k * u ∧ ∃ B : Finset ℤ,
      (∀ b ∈ B, 0 ≤ b ∧ b < (2:ℤ)^k) ∧ (∀ a ∈ B, h (a :: l) - h l ≤ (4/c)*u) ∧
      (2^k)^8 ≤ B.card^⌈16/c⌉₊ := by
  let t := ⌊c * k / 4⌋₊
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have htle : (t:ℝ) ≤ c * k / 4 := Nat.floor_le (by positivity)
  have ht : t < k := Nat.cast_lt (α := ℝ) |>.mp (by
    linarith only [htle, mul_le_mul_of_nonneg_right hc1 hkp.le, hkp])
  have hbudget : (↑t + 1) * (4 / c * u) > ↑k * u ∨ u = 0 := by
    rcases hu.eq_or_lt with he | hp
    · exact Or.inr he.symm
    left
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hp
    rw [← mul_div_assoc, lt_div_iff₀ hc]
    have hlt : c * k / 4 < (t:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hlt]
  obtain ⟨l, hl, B, hB, hstep, hbp, hnn, _, hlog⟩ :=
    select_log F h hk hu h0 hmono hF ht (by positivity) hbudget hcount
  refine ⟨l, hl, B, hB, hstep, ?_⟩
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hm : 0 ≤ (k:ℝ) * log 2 := by positivity
  have hrate : c * k * log 2 / 2 ≤ log B.card := by
    apply le_of_mul_le_mul_left _ hkp
    linarith only [hm, hlog, mul_le_mul_of_nonneg_right htle hm,
      mul_le_mul_of_nonneg_right hlarge hm, mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ _) hnn]
  have hreal : ((2:ℝ)^k)^8 ≤ (B.card:ℝ)^⌈16/c⌉₊ := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_pow, log_pow]
    calc
      (↑(8:ℕ) : ℝ) * (k * log 2) = 16 / c * (c * k * log 2 / 2) := by
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) hrate (by positivity) (by positivity)
  exact_mod_cast hreal

/-- A deficit of k^(2-η) bits leaves a common alphabet of index
strictly below 2^(ceil (6 k^(1-η)) - 1). -/
theorem select_dense (F : Finset (List ℤ)) (h : List ℤ → ℝ)
    {k : ℕ} {u : ℝ} (hk : 0 < k) (hu : 0 ≤ u)
    (h0 : h [] = 0) (hmono : ∀ a l, h l ≤ h (a :: l))
    (hF : ∀ w ∈ F, w.length = k ∧ (∀ a ∈ w, 0 ≤ a ∧ a < (2:ℤ)^k) ∧ h w ≤ ↑k * u)
    {η : ℝ} (_he : 0 < η) (he1 : η ≤ 1)
    (hcount : (2:ℝ)^((k:ℝ)^2 - (k:ℝ)^((2:ℝ)-η)) ≤ F.card) :
    ∃ l : List ℤ, h l ≤ ↑k * u ∧ ∃ B : Finset ℤ,
      (∀ b ∈ B, 0 ≤ b ∧ b < (2:ℤ)^k) ∧ (∀ a ∈ B, h (a :: l) - h l ≤ 2*u) ∧
      2*2^k < B.card * 2^⌈6*(k:ℝ)^((1:ℝ)-η)⌉₊ := by
  let t := ⌊(k:ℝ) / 2⌋₊
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have htle : (t:ℝ) ≤ k / 2 := Nat.floor_le (by positivity)
  have ht : t < k := Nat.cast_lt (α := ℝ) |>.mp (by linarith only [htle, hkp])
  have hbudget : (↑t + 1) * (2 * u) > ↑k * u ∨ u = 0 := by
    rcases hu.eq_or_lt with heq | hp
    · exact Or.inr heq.symm
    left
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hp
    have hlt : (k:ℝ) / 2 < (t:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hlt]
  obtain ⟨l, hl, B, hB, hstep, hbp, _, hle, hlog⟩ :=
    select_log F h hk hu h0 hmono hF ht (by positivity) hbudget hcount
  refine ⟨l, hl, B, hB, hstep, ?_⟩
  let d := (k:ℝ)^((1:ℝ)-η)
  have hd : 1 ≤ d := one_le_rpow (by exact_mod_cast hk) (sub_nonneg.mpr he1)
  have hpow : (k:ℝ)^((2:ℝ)-η) = d * k := by
    rw [show 2 - η = 1 - η + 1 by ring, rpow_add_one hkp.ne']
  rw [hpow] at hlog
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hdef : (k:ℝ) * log 2 - log B.card ≤ 2 * (1 + d) * log 2 := by
    apply le_of_mul_le_mul_left _ hkp
    linarith only [hlog, mul_le_mul_of_nonneg_right htle (sub_nonneg.mpr hle)]
  have hreal : 2 * (2:ℝ)^k < B.card * (2:ℝ)^⌈6*d⌉₊ := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul hbp.ne' (by positivity),
      log_pow, log_pow]
    linarith only [hdef, mul_le_mul_of_nonneg_right (Nat.le_ceil (6*d)) h2.le,
      mul_le_mul_of_nonneg_right hd h2.le, h2]
  exact_mod_cast hreal

end Reduction
