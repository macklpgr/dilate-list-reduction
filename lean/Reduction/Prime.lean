import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-!
# Covering the coefficient interval without division in the ambient group

Over a prime field, two distinct affine functions agree at most once.
Counting these coincidences gives a slope for which the image of a rectangle
occupies a strict majority of the field. We lift differences to integer
identities before acting on any abelian group.
-/

namespace Reduction

open Finset

private lemma collision_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card ^ 2 ≤ (s.image f).card * ∑ x ∈ s, (s.filter fun y => f y = f x).card := by
  let n (b : β) := (s.filter fun x => f x = b).card
  calc
    s.card ^ 2 = (∑ b ∈ s.image f, n b) ^ 2 := congrArg (· ^ 2) (card_eq_sum_card_image f s)
    _ ≤ (s.image f).card * ∑ b ∈ s.image f, n b ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (s.image f) 1 n
    _ = _ := by
      apply congrArg ((s.image f).card * ·)
      rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
        (fun i hi => mem_image_of_mem _ hi) (fun x => n (f x))]
      refine sum_congr rfl fun b _ => ?_
      calc
        n b ^ 2 = ∑ _x ∈ s.filter (fun x => f x = b), n b := by simp [n, sq]
        _ = _ := sum_congr rfl fun x hx => congrArg n (mem_filter.mp hx).2.symm

private lemma majority_image {α : Type} {p : ℕ} [NeZero p]
    (s : Finset α) (f : ZMod p → α → ZMod p) (hs : p < s.card)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ a b, f a x = f a y → f b x = f b y → a = b) :
    ∃ a, p < 2 * (s.image (f a)).card := by
  classical
  let N (a : ZMod p) := ∑ x ∈ s, (s.filter fun y => f a y = f a x).card
  have hu : ∑ a, N a ≤ s.card * (s.card + p) := by
    unfold N
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ s, (s.card + p) := by
        refine sum_le_sum fun x hx => ?_
        simp_rw [card_filter]
        rw [sum_comm]
        calc
          _ ≤ ∑ y ∈ s, (1 + if y = x then p else 0) := by
            refine sum_le_sum fun y hy => ?_
            rw [← card_filter]
            by_cases hxy : y = x
            · simp [hxy, ZMod.card]
            · rw [if_neg hxy, add_zero]
              refine card_le_one.mpr fun a ha b hb =>
                h y hy x hx hxy a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
          _ = _ := by simp [sum_add_distrib, hx]
      _ = _ := by simp
  by_contra! hn
  have hl : ∑ _a : ZMod p, 2 * s.card ^ 2 ≤ p * ∑ a, N a := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    calc
      _ ≤ 2 * ((s.image (f a)).card * N a) :=
        Nat.mul_le_mul_left 2 (collision_bound s (f a))
      _ ≤ p * N a := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (hn a)
  simp only [sum_const, card_univ, ZMod.card, smul_eq_mul] at hl
  have hn' := (Nat.le_of_mul_le_mul_left hl (NeZero.pos p)).trans hu
  have hss : s.card + p < s.card + s.card := Nat.add_lt_add_left hs _
  have ht := Nat.mul_lt_mul_of_pos_left hss ((NeZero.pos p).trans hs)
  rw [show 2 * s.card ^ 2 = s.card * (s.card + s.card) by ring] at hn'
  exact ht.not_ge hn'

private lemma majority_difference {p : ℕ} [NeZero p] (s : Finset (ZMod p))
    (hs : p < 2 * s.card) (z : ZMod p) :
    ∃ a ∈ s, ∃ b ∈ s, a - b = z := by
  have overlap : ¬ Disjoint s (s.image (z + ·)) := by
    intro hd
    have hc := card_le_univ (s ∪ s.image (z + ·))
    rw [card_union_of_disjoint hd, card_image_of_injective _
      (show Function.Injective (z + ·) from fun _ _ h => add_left_cancel h),
      ZMod.card, ← two_mul] at hc
    exact hs.not_ge hc
  obtain ⟨a, ha, ha'⟩ := not_disjoint_iff.mp overlap
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha'
  exact ⟨_, ha, b, hb, add_sub_cancel_right _ _⟩

private lemma affine_majority {p : ℕ} [Fact p.Prime] {B : Finset ℤ}
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b < (p : ℤ)) {R : ℕ} (hR : R < p) (hn : p < B.card * R) :
    ∃ m : ZMod p, ∀ z : ZMod p, ∃ b ∈ B, ∃ c ∈ B, ∃ i < R, ∃ j < R,
      b + m * i - (c + m * j) = z := by
  let s := B ×ˢ range R
  let f (m : ZMod p) (x : ℤ × ℕ) : ZMod p := x.1 + m * x.2
  have hs : p < s.card := by simpa [s] using hn
  have pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ a b,
      f a x = f a y → f b x = f b y → a = b := by
    rintro ⟨u,i⟩ hx ⟨v,j⟩ hy hxy a b ha hb
    obtain ⟨hu, hi⟩ := mem_product.mp hx
    obtain ⟨hv, hj⟩ := mem_product.mp hy
    simp only [f] at ha hb
    have hd : (i : ZMod p) - j ≠ 0 := by
      intro hij
      have hc := sub_eq_zero.mp hij
      rw [hc] at ha
      have he := (ZMod.intCast_eq_intCast_iff' u v p).mp (add_right_cancel ha)
      rw [Int.emod_eq_of_lt (hB u hu).1 (hB u hu).2,
          Int.emod_eq_of_lt (hB v hv).1 (hB v hv).2] at he
      have he' := congrArg ZMod.val hc
      rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans hR),
        ZMod.val_natCast_of_lt ((mem_range.mp hj).trans hR)] at he'
      exact hxy (Prod.ext he he')
    apply mul_right_cancel₀ hd
    rw [mul_sub, mul_sub]
    exact (sub_eq_sub_iff_add_eq_add.mpr (by
      calc
        a * i + b * j = (v - u + a * j) + b * j := by
          rw [sub_add_eq_add_sub, ← ha, add_sub_cancel_left]
        _ = b * i + a * j := by
          rw [add_right_comm, sub_add_eq_add_sub, ← hb, add_sub_cancel_left]))
  obtain ⟨m, hm⟩ := majority_image s f hs pair
  refine ⟨m, fun z => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := majority_difference _ hm z
  obtain ⟨⟨u,i⟩, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨⟨v,j⟩, hv, rfl⟩ := mem_image.mp hy
  simp only [s, mem_product, mem_range] at hu hv
  exact ⟨u, hu.1, v, hv.1, i, hu.2, j, hv.2, hxy⟩

/-- Two multipliers, shared across the whole signed interval. The short
coefficients in each representation are bounded by the same number R + 2.
The equation is in the integers, so no torsion restriction is needed. -/
theorem prime_cover {L : ℕ} (hL : 2 ≤ L) {B : Finset ℤ} (hB : B.Nonempty)
    (hBL : ∀ b ∈ B, 0 ≤ b ∧ b < (L : ℤ)) {R : ℕ} (hR : 2 * L < B.card * R) :
    ∃ m p : ℤ, |m| ≤ 2 * (L : ℤ) ∧ |p| ≤ 2 * (L : ℤ) ∧
      ∀ z : ℤ, |z| ≤ (L : ℤ) → ∃ b ∈ B, ∃ c ∈ B, ∃ x y : ℤ,
        |x| ≤ (R : ℤ) + 2 ∧ |y| ≤ (R : ℤ) + 2 ∧ z = b - c + m * x + p * y := by
  by_cases hsmall : R < L
  · obtain ⟨p, hp, hLp, hpL⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
    let _ : Fact p.Prime := ⟨hp⟩
    have hBP (b) (hb : b ∈ B) : 0 ≤ b ∧ b < (p : ℤ) :=
      ⟨(hBL b hb).1, (hBL b hb).2.trans (by exact_mod_cast hLp)⟩
    obtain ⟨m, hm⟩ := affine_majority hBP (hsmall.trans hLp) (hpL.trans_lt hR)
    have hmp := m.val_lt
    refine ⟨m.val, p, by rw [abs_le]; omega, by rw [abs_le]; omega, fun z hz => ?_⟩
    obtain ⟨b, hb, c, hc, i, hi, j, hj, he⟩ := hm z
    let x : ℤ := i - (j : ℤ)
    have hx : |x| ≤ (R : ℤ) := by rw [abs_le]; unfold x; omega
    have he' : ((b - c + (m.val : ℤ) * x : ℤ) : ZMod p) = z := by
      simp only [x, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      rw [ZMod.natCast_val, ZMod.cast_id, ← he]
      ring
    obtain ⟨y, hy⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp he'
    refine ⟨b, hb, c, hc, x, y, by omega, ?_, (sub_eq_iff_eq_add'.mp hy)⟩
    have hb' := hBL b hb
    have hc' := hBL c hc
    have hm' : |(m.val : ℤ) * x| ≤ (p : ℤ) * R := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_le]; omega) hx (abs_nonneg _) (by omega)
    apply le_of_mul_le_mul_left _ (show 0 < (p : ℤ) by omega)
    calc
      (p : ℤ) * |y| = |(p : ℤ) * y| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
      _ = |z - (b - c + m.val * x)| := congrArg abs hy.symm
      _ ≤ (p : ℤ) * (R + 2) := by
        rw [mul_add, abs_le]
        rw [abs_le] at hz hm'
        omega
  · obtain ⟨b, hb⟩ := hB
    refine ⟨1, 0, by rw [abs_le]; omega, by rw [abs_le]; omega, fun z hz => ?_⟩
    exact ⟨b, hb, b, hb, z, 0, by omega, by rw [abs_zero]; omega, by simp⟩

end Reduction
