import Projections.DilateManySets

/-!
# Good lists and the extra copy of A

The independent choices in a sum of dilates are indexed by positions.
The extra choice for the initial 1 is present even if the list already
contains one or more copies of 1.
-/

namespace Reduction

open Finset Real Projections.Dilate Projections.Dilate.Dist
  Projections.Dilate.Many Projections.Dilate.Gibbs
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [AddCommGroup G]

/-- The doubling constant of A. We use this for nonempty A. -/
def doubling (A : Finset G) : ℝ := (dilates 1 1 A A).card / (A.card : ℝ)

/-- All ordered k-tuples of unsigned k-bit coefficients, with repetitions. -/
def unsigned (k : ℕ) : Finset (List ℤ) :=
  (Fintype.piFinset (fun _ : Fin k => Ico (0:ℤ) (2 ^ k))).image List.ofFn

/-- Count a list if its sum of dilates, after adding A once, is small. -/
def goodLists (A : Finset G) (k : ℕ) (C : ℝ) : Finset (List ℤ) :=
  (unsigned k).filter fun w =>
    ((sumset (1 :: w) A).card : ℝ) ≤ (A.card : ℝ) * doubling A ^ (C * k)

/-- Shannon entropy gained by adding all positions to one fresh copy of P. -/
def costAt (P : Projections.Dilate.Dist G) (l : List ℤ) : ℝ :=
  (roll P P l).H - P.H

theorem mem_unsigned {k : ℕ} {w : List ℤ} :
    w ∈ unsigned k ↔ w.length = k ∧ ∀ a ∈ w, 0 ≤ a ∧ a < (2:ℤ)^k := by
  constructor
  · intro hw
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hw
    refine ⟨List.length_ofFn, ?_⟩
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact mem_Ico.mp (Fintype.mem_piFinset.mp hf i)
  · rintro ⟨rfl, hw⟩
    exact mem_image.mpr ⟨w.get, Fintype.mem_piFinset.mpr
      (fun i => mem_Ico.mpr (hw _ (w.get_mem i))), List.ofFn_get w⟩

theorem card_unsigned (k : ℕ) : (unsigned k).card = 2 ^ (k ^ 2) := by
  rw [unsigned, card_image_of_injective _ List.ofFn_injective,
    Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Int.card_Ico, sub_zero, show (2:ℤ)^k = ↑((2:ℕ)^k) by norm_cast,
    Int.toNat_natCast, ← pow_mul, sq]

theorem mem_goodLists {A : Finset G} {k : ℕ} {C : ℝ} {w : List ℤ} :
    w ∈ goodLists A k C ↔ w.length = k ∧ (∀ a ∈ w, 0 ≤ a ∧ a < (2:ℤ)^k) ∧
      ((sumset (1 :: w) A).card : ℝ) ≤ (A.card : ℝ) * doubling A ^ (C * k) := by
  rw [goodLists, mem_filter, mem_unsigned, and_assoc]

theorem dilates_one (A : Finset G) : dilates 1 1 A A = A + A := by
  ext x
  rw [mem_add]
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact ⟨a, ha, b, hb, by simp⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact mem_sums ha hb

theorem sumset_one (w : List ℤ) (A : Finset G) :
    sumset (1 :: w) A = A + sumset w A := by
  have splitSum (y : Fin (w.length + 1) → G) :
      (∑ i : Fin (w.length + 1), (1 :: w).get i • y i) = y 0 + ∑ i, w.get i • y i.succ := by
    rw [Fin.sum_univ_succ, List.get_cons_zero, one_smul]
    rfl
  ext x
  rw [mem_sumset, mem_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y 0, hy 0, _, mem_sumset.mpr ⟨fun i => y i.succ, fun i => hy i.succ, rfl⟩,
      (splitSum y).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_sumset.mp hb
    refine ⟨Fin.cons a z, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using hz i
    · exact (splitSum (Fin.cons a z)).trans (by simp)

theorem one_le_doubling {A : Finset G} (hA : A.Nonempty) : 1 ≤ doubling A := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  rw [doubling, dilates_one, one_le_div ha]
  exact Nat.cast_le.mpr (card_le_card_add_right hA)

theorem log_doubling {A : Finset G} (hA : A.Nonempty) : log (doubling A) = spread A := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hd : 0 < ((dilates 1 1 A A).card : ℝ) := by
    exact_mod_cast card_pos.mpr (dilates_nonempty hA hA 1 1)
  exact log_div hd.ne' ha.ne'

theorem costAt_nil (P : Projections.Dilate.Dist G) : costAt P [] = 0 := by
  simp [costAt, roll]

theorem costAt_mono (P : Projections.Dilate.Dist G) (a : ℤ) (l : List ℤ) :
    costAt P l ≤ costAt P (a :: l) := by
  rw [costAt, costAt, roll]
  exact sub_le_sub (H_cv_right _ _) le_rfl

theorem roll_one (P : Projections.Dilate.Dist G) (w : List ℤ) :
    roll P (point 0) (1 :: w) = roll P P w := by
  rw [roll, sc_one, ← roll_left, cv_zero]

theorem good_cost {A : Finset G} (hA : A.Nonempty) {k : ℕ} {C : ℝ} :
    ∀ w ∈ goodLists A k C, w.length = k ∧ (∀ a ∈ w, 0 ≤ a ∧ a < (2:ℤ)^k) ∧
      costAt (Dist.uniform A hA) w ≤ ↑k * (C * spread A) := by
  intro w hw
  obtain ⟨hlen, hbits, hc⟩ := mem_goodLists.mp hw
  refine ⟨hlen, hbits, ?_⟩
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hd : 0 < doubling A := lt_of_lt_of_le zero_lt_one (one_le_doubling hA)
  have hs : 0 < ((sumset (1 :: w) A).card : ℝ) := by
    obtain ⟨a, ha'⟩ := hA
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_sumset.mpr ⟨fun _ => a, fun _ => ha', rfl⟩⟩)
  have hlog := log_le_log hs hc
  rw [log_mul ha.ne' (rpow_pos_of_pos hd _).ne', log_rpow hd, log_doubling hA] at hlog
  have he := Gibbs.Pairing.H_support (roll (Dist.uniform A hA) (point 0) (1 :: w))
  rw [roll_support, roll_one] at he
  rw [costAt, H_uniform]
  linarith only [he, hlog]

/-- The zero word is always good for a nonnegative exponent. -/
theorem zero_good {A : Finset G} (hA : A.Nonempty) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    List.replicate k (0 : ℤ) ∈ goodLists A k C := by
  refine mem_goodLists.mpr ⟨List.length_replicate, ?_, ?_⟩
  · intro a ha
    have he : a = 0 := (List.mem_replicate.mp ha).2
    subst a
    exact ⟨le_rfl, by positivity⟩
  · let P := Dist.uniform A hA
    have hr (j : ℕ) : roll P P (List.replicate j 0) = P := by
      induction j with
      | zero => rfl
      | succ j ih => rw [List.replicate_succ, roll, sc_zero, zero_cv, ih]
    rw [← roll_support _ hA, roll_one, hr k]
    change (A.card : ℝ) ≤ A.card * doubling A ^ (C * k)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_rpow (one_le_doubling hA) (by positivity))

/-- A uniform bound at length k+1, applied after adjoining the coefficient
1, makes every unsigned word good at length k with twice the constant. -/
theorem all_good {A : Finset G} (hA : A.Nonempty) {k : ℕ} (hk : 0 < k)
    {C : ℝ} (hC : 0 ≤ C)
    (hall : ∀ v : List ℤ, v.length = k + 1 → (∀ a ∈ v, |a| ≤ (2:ℤ)^(k+1)) →
      ((sumset v A).card : ℝ) ≤ A.card * doubling A ^ (C * ((k:ℝ)+1))) :
    goodLists A k (2 * C) = unsigned k := by
  refine Subset.antisymm (filter_subset _ _) ?_
  intro w hw
  obtain ⟨hlen, hbits⟩ := mem_unsigned.mp hw
  refine mem_goodLists.mpr ⟨hlen, hbits, ?_⟩
  have hv : ∀ a ∈ (1 : ℤ) :: w, |a| ≤ (2:ℤ)^(k+1) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [abs_one]
      exact one_le_pow₀ (by norm_num)
    obtain ⟨hlo, hhi⟩ := hbits a ha
    rw [abs_of_nonneg hlo]
    exact hhi.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  refine (hall (1 :: w) (by simp [hlen]) hv).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply rpow_le_rpow_of_exponent_le (one_le_doubling hA)
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left h1 hC]

end
end Reduction
