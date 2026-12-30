import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Reduction
open Finset

private def inProgression (B : Finset ℤ) (a : ℤ) (D M : ℕ) (E : Finset ℤ) : Prop :=
  ∀ e ∈ E, 0 ≤ e ∧ e < (M : ℤ) ∧ a + (D : ℤ) * e ∈ B

/-- Only the number of points and the length enter the score. Thus there are
finitely many scores, even allowing progressions with arbitrary origin and step. -/
private lemma bestProgression {L : ℕ} (n : ℕ) (hL : 0 < L)
    {B : Finset ℤ} (hB : ∀ b ∈ B, 0 ≤ b ∧ b < (L : ℤ)) :
    ∃ (a : ℤ) (D M : ℕ) (E : Finset ℤ), 0 < D ∧ 0 < M ∧ M ≤ L ∧
      inProgression B a D M E ∧
      ∀ (b : ℤ) (d m : ℕ) (F : Finset ℤ), 0 < d → 0 < m → m ≤ L →
        inProgression B b d m F → F.card ^ n * M ^ 4 ≤ E.card ^ n * m ^ 4 := by
  classical
  let S := ((range (L + 1)) ×ˢ (range (L + 1))).filter (fun x =>
    0 < x.2 ∧ x.2 ≤ L ∧ ∃ (a : ℤ) (D : ℕ) (E : Finset ℤ),
      0 < D ∧ E.card = x.1 ∧ inProgression B a D x.2 E)
  have mem (a : ℤ) (D M : ℕ) (E : Finset ℤ) (hd : 0 < D) (hm : 0 < M)
      (hl : M ≤ L) (h : inProgression B a D M E) : (E.card, M) ∈ S := by
    have he : E ⊆ Ico (0 : ℤ) M := by
      intro e he
      exact mem_Ico.mpr ⟨(h e he).1,(h e he).2.1⟩
    have hc := card_le_card he
    simp [Int.card_Ico] at hc
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩,
      hm, hl, a, D, E, hd, rfl, h⟩ <;> dsimp <;> omega
  have hne : S.Nonempty := by
    refine ⟨_,mem 0 1 L B (by decide) hL le_rfl ?_⟩
    intro e he
    exact ⟨(hB e he).1,(hB e he).2,by simpa⟩
  obtain ⟨⟨c,M⟩,hmem,hmax⟩ := S.exists_max_image
    (fun x : ℕ × ℕ => (x.1 : ℝ)^n / (x.2 : ℝ)^4) hne
  obtain ⟨hm,hl,a,D,E,hd,hc,h⟩ := (mem_filter.mp hmem).2
  refine ⟨a,D,M,E,hd,hm,hl,h,?_⟩
  intro b d m F hd' hm' hl' hh
  have hcmp := hmax _ (mem b d m F hd' hm' hl' hh)
  dsimp at hc hm hcmp
  rw [← hc, div_le_div_iff₀ (by positivity) (by positivity)] at hcmp
  exact_mod_cast hcmp

private lemma shortStep {L D M : ℕ} {a : ℤ} {E B : Finset ℤ}
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b < (L : ℤ)) (h : inProgression B a D M E)
    (hE : 1 < E.card) : D < L := by
  have less (x y : ℤ) (hx : x ∈ E) (hy : y ∈ E) (hxy : x < y) : D < L := by
    have h1 := (hB _ (h x hx).2.2).1
    have h2 := (hB _ (h y hy).2.2).2
    have h3 := mul_le_mul_of_nonneg_left (show x + 1 ≤ y by omega) (Int.natCast_nonneg D)
    rw [mul_add,mul_one] at h3
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hE
  rcases lt_or_gt_of_ne hxy with hlt|hlt
  · exact less x y hx hy hlt
  · exact less y x hy hx hlt

/-- A residue class in a short window is itself the image of an interval,
so it can be tested in the same optimization. -/
private lemma recenter {D M g q : ℕ} {a : ℤ} {E B : Finset ℤ}
    (h : inProgression B a D M E) (z : ℤ) (hg : 0 < g) (hq : 0 < q) :
    ∃ F : Finset ℤ,
      F.card = (E.filter (fun e => (g : ℤ) ∣ e - z ∧ |e - z| ≤ (g : ℤ)*q)).card ∧
      inProgression B (a + D * (z - g * (q : ℤ))) (D*g) (3*q) F := by
  let T := E.filter (fun e => (g : ℤ) ∣ e - z ∧ |e - z| ≤ (g : ℤ)*q)
  let f (e : ℤ) := (e - z) / (g : ℤ) + q
  have eq (e : ℤ) (he : e ∈ T) : (g : ℤ) * ((e - z) / (g : ℤ)) = e - z :=
    Int.mul_ediv_cancel' (mem_filter.mp he).2.1
  refine ⟨T.image f, card_image_iff.mpr ?_, ?_⟩
  · intro x hx y hy he
    have hdiv := add_right_cancel (show (x - z) / (g : ℤ) + q = (y - z) / (g : ℤ) + q from he)
    have hc := eq x hx
    rw [hdiv,eq y hy] at hc
    omega
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  have hv := eq x hx
  have hp : 0 < (g : ℤ) := by omega
  obtain ⟨hx1,hx2⟩ := abs_le.mp (mem_filter.mp hx).2.2
  rw [← hv] at hx1 hx2
  rw [← mul_neg] at hx1
  have hlo := le_of_mul_le_mul_left hx1 hp
  have hhi := le_of_mul_le_mul_left hx2 hp
  refine ⟨by unfold f; omega, by unfold f; omega, ?_⟩
  have heq : a + D * (z - g * (q : ℤ)) + ((D*g : ℕ) : ℤ) * f x = a + D*x := by
    unfold f
    rw [Nat.cast_mul, mul_assoc (D : ℤ) (g : ℤ), mul_add (g : ℤ), hv]
    ring
  rw [heq]
  exact (h x (mem_filter.mp hx).1).2.2

/-- Normalize a large alphabet. Maximize the ratio of the nth power of
the population to the fourth power of the length. -/
theorem normalize {L n : ℕ} (hL : 2 ≤ L) {B : Finset ℤ}
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b < (L:ℤ)) (hsize : L^8 ≤ B.card^n) :
    ∃ (a : ℤ) (D M : ℕ) (E : Finset ℤ),
      0 < D ∧ D < L ∧ 0 < M ∧ M ≤ L ∧
      (∀ e ∈ E, 0 ≤ e ∧ e < (M:ℤ) ∧ a + (D:ℤ)*e ∈ B) ∧ L*M ≤ E.card^n ∧
      ∀ (z : ℤ) (g q : ℕ), 0 < g → 0 < q →
        ((E.filter (fun e => (g:ℤ) ∣ e - z ∧ |e - z| ≤ (g:ℤ)*q)).card)^n * M^4 ≤
          E.card^n * (3*q)^4 := by
  have hL' : 0 < L := by omega
  obtain ⟨a,D,M,E,hd,hm,hl,h,hmax⟩ := bestProgression n hL' hB
  have hcmp := hmax 0 1 L B (by decide) hL' le_rfl (by
    intro e he
    exact ⟨(hB e he).1,(hB e he).2,by simpa⟩)
  have hcard : L*M ≤ E.card^n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L^4 by positivity)
    calc
      L*M * L^4 ≤ L^4 * M^4 * L^4 := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul <;> simpa using
          (Nat.pow_le_pow_right (by assumption) (show 1 ≤ 4 by decide))
      _ = L^8 * M^4 := by ring
      _ ≤ E.card^n * L^4 := (Nat.mul_le_mul_right _ hsize).trans hcmp
  have hE : 1 < E.card := by
    by_contra! hle
    have hh : E.card ^ n ≤ 1 := by simpa using Nat.pow_le_pow_left hle n
    have := (Nat.mul_le_mul hL hm).trans (hcard.trans hh)
    omega
  refine ⟨a,D,M,E,hd,shortStep hB h hE,hm,hl,h,hcard,?_⟩
  intro z g q hg hq
  by_cases hqL : 3*q ≤ L
  · obtain ⟨F,hF,hFit⟩ := recenter h z hg hq
    rw [← hF]
    exact hmax _ _ _ _ (Nat.mul_pos hd hg) (by omega) hqL hFit
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left (card_filter_le _ _) _)
      (Nat.pow_le_pow_left (by omega) _)

end Reduction
