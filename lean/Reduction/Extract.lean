import Projections.DilateManySets

/-!
# Extracting a common set of coefficients by counting words

Read each word from right to left. With a fixed suffix, the next letter
is cheap if its cost increment is at most the threshold. If there are
at most b cheap children of each visited node, giving the other edges
weight b / |S| bounds the total weight at depth k by (2 b)^k.
-/

namespace Reduction

open Finset
open scoped Classical
noncomputable section

private def expensive (h : List ℤ → ℝ) (T : ℝ) : List ℤ → ℕ
  | [] => 0
  | a :: l => if h (a :: l) - h l ≤ T then expensive h T l else expensive h T l + 1

private lemma cost_lt {h : List ℤ → ℝ} (T : ℝ) (h0 : h [] = 0)
    (hmono : ∀ a l, h l ≤ h (a :: l)) (w : List ℤ) :
    (expensive h T w : ℝ) * T ≤ h w ∧
    (0 < expensive h T w → (expensive h T w : ℝ) * T < h w) := by
  induction w with
  | nil => simp [expensive, h0]
  | cons a l ih =>
    rw [expensive]
    split
    · exact ⟨ih.1.trans (hmono a l), fun hp => (ih.2 hp).trans_le (hmono a l)⟩
    · next he =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hlt : (expensive h T l : ℝ) * T + T < h (a :: l) := by
          linarith only [ih.1, he]
        exact ⟨hlt.le, fun _ => hlt⟩

private lemma cheap_letter {h : List ℤ → ℝ} {S : Finset ℤ} {T H : ℝ}
    (hmono : ∀ a l, h l ≤ h (a :: l)) (w : List ℤ)
    (hw : ∀ a ∈ w, a ∈ S) (hc : h w ≤ H) (he : expensive h T w < w.length) :
    ∃ l : List ℤ, h l ≤ H ∧ ∃ a ∈ S, h (a :: l) - h l ≤ T := by
  induction w with
  | nil => simp at he
  | cons a l ih =>
    have hl := (hmono a l).trans hc
    by_cases ha : h (a :: l) - h l ≤ T
    · exact ⟨l, hl, a, hw a (by simp), ha⟩
    · apply ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) hl
      simpa [expensive, ha] using he

private lemma weight_bound (S : Finset ℤ) (h : List ℤ → ℝ) (H T b q : ℝ)
    (hmono : ∀ a l, h l ≤ h (a :: l))
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hs : (S.card : ℝ) * q = b)
    (hmax : ∀ l, h l ≤ H → ((S.filter (fun a => h (a :: l) - h l ≤ T)).card : ℝ) ≤ b)
    (n : ℕ) (F : Finset (List ℤ))
    (hF : ∀ w ∈ F, w.length = n ∧ (∀ a ∈ w, a ∈ S) ∧ h w ≤ H) :
    ∑ w ∈ F, q ^ expensive h T w ≤ (2 * b) ^ n := by
  induction n generalizing F with
  | zero =>
    have sub : F ⊆ {[]} := by
      intro w hw
      simp [(List.length_eq_zero_iff.mp (hF w hw).1)]
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    simp [expensive]
  | succ n ih =>
    let D := F.image List.tail
    have hD : ∀ l ∈ D, l.length = n ∧ (∀ a ∈ l, a ∈ S) ∧ h l ≤ H := by
      intro l hl
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hl
      obtain ⟨hlen, ha, hc⟩ := hF w hw
      cases w with
      | nil => simp at hlen
      | cons a l =>
        exact ⟨Nat.succ.inj hlen, fun c hc' => ha c (List.mem_cons_of_mem _ hc'),
          (hmono a l).trans hc⟩
    have step (l : List ℤ) (hl : l ∈ D) :
        ∑ w ∈ F with w.tail = l, q ^ expensive h T w ≤ 2 * b * q ^ expensive h T l := by
      have sub : (F.filter fun w => w.tail = l) ⊆ S.image (fun a => a :: l) := by
        intro w hw
        obtain ⟨hwF, rfl⟩ := mem_filter.mp hw
        obtain ⟨hlen, ha, _⟩ := hF w hwF
        cases w with
        | nil => simp at hlen
        | cons a l => exact mem_image.mpr ⟨a, ha a (by simp), rfl⟩
      refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
      rw [sum_image (by intro x _ y _ hxy; exact (List.cons.inj hxy).1)]
      let p := fun a => h (a :: l) - h l ≤ T
      rw [← sum_filter_add_sum_filter_not S p]
      have good : ∑ a ∈ S with p a, q ^ expensive h T (a :: l) ≤ b * q ^ expensive h T l := by
        have hle := hmax l (hD l hl).2.2
        refine (sum_le_card_nsmul _ _ (q ^ expensive h T l) ?_).trans ?_
        · intro a ha
          rw [expensive, if_pos (mem_filter.mp ha).2]
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      have bad : ∑ a ∈ S with ¬p a, q ^ expensive h T (a :: l) ≤ b * q ^ expensive h T l := by
        refine (sum_le_card_nsmul _ _ (q * q ^ expensive h T l) ?_).trans ?_
        · intro a ha
          rw [expensive, if_neg (mem_filter.mp ha).2, pow_succ']
        · rw [nsmul_eq_mul, ← mul_assoc]
          have hle : ((S.filter fun a => ¬p a).card : ℝ) ≤ S.card :=
            Nat.cast_le.mpr (card_le_card (filter_subset _ _))
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hle hq).trans_eq hs) (by positivity)
      linarith only [good, bad]
    rw [← sum_fiberwise_of_maps_to (g := List.tail) (t := D)
      (fun w hw => mem_image_of_mem _ hw)]
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih D hD) (by positivity)

/-- In any nonempty collection of words with cost at most k·u, at most t
increments can exceed T. The largest cheap alphabet at a suffix within
budget consequently controls the cardinality of the entire collection. -/
theorem extract (S : Finset ℤ) (F : Finset (List ℤ)) (h : List ℤ → ℝ)
    {k t : ℕ} {u T : ℝ} (hk : 0 < k) (ht : t < k) (hu : 0 ≤ u) (hT : 0 ≤ T)
    (hbudget : (↑t + 1) * T > ↑k * u ∨ u = 0)
    (h0 : h [] = 0) (hmono : ∀ a l, h l ≤ h (a :: l)) (hne : F.Nonempty)
    (hF : ∀ w ∈ F, w.length = k ∧ (∀ a ∈ w, a ∈ S) ∧ h w ≤ ↑k * u) :
    ∃ l : List ℤ, h l ≤ ↑k * u ∧ ∃ B : Finset ℤ, B ⊆ S ∧ B.Nonempty ∧
      (∀ a ∈ B, h (a :: l) - h l ≤ T) ∧
      (F.card : ℝ) ≤ 2^k * (S.card : ℝ)^t * (B.card : ℝ)^(k-t) := by
  have bound (w) (hw : w ∈ F) : expensive h T w ≤ t := by
    by_contra! hbad
    have hlt := (cost_lt T h0 hmono w).2 (Nat.zero_le t |>.trans_lt hbad)
    have hge : (↑t + 1 : ℝ) ≤ expensive h T w := by exact_mod_cast hbad
    have hsmall := ((mul_le_mul_of_nonneg_right hge hT).trans_lt hlt).trans_le (hF w hw).2.2
    rcases hbudget with hgt | rfl
    · exact (not_lt_of_ge hgt.le) hsmall
    · rw [mul_zero] at hsmall
      exact (not_lt_of_ge (by positivity)) hsmall
  let alph := fun l => S.filter (fun a => h (a :: l) - h l ≤ T)
  let choices := S.powerset.filter (fun B => ∃ l, h l ≤ ↑k * u ∧ alph l = B)
  have valid (l) (hl : h l ≤ ↑k * u) : alph l ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), l, hl, rfl⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image choices Finset.card
    ⟨_, valid [] (h0.trans_le (by positivity))⟩
  obtain ⟨hsub, l, hl, heq⟩ := mem_filter.mp hB
  have hBS := mem_powerset.mp hsub
  have hb : B.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hlen, hwS, hc⟩ := hF w hw
    obtain ⟨v, hv, a, ha, ha'⟩ :=
      cheap_letter hmono w hwS hc ((bound w hw).trans_lt (by omega))
    exact card_pos.mp ((card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, ha'⟩⟩).trans_le
      (hmax _ (valid v hv)))
  refine ⟨l, hl, B, hBS, hb, ?_, ?_⟩
  · intro a ha
    rw [← heq] at ha
    exact (mem_filter.mp ha).2
  have hbp : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hb
  have hsp : 0 < (S.card : ℝ) := hbp.trans_le (Nat.cast_le.mpr (card_le_card hBS))
  let q := (B.card : ℝ) / S.card
  have hqp : 0 < q := div_pos hbp hsp
  have hq : q ≤ 1 := (div_le_one hsp).mpr (Nat.cast_le.mpr (card_le_card hBS))
  have hs : (S.card : ℝ) * q = B.card := mul_div_cancel₀ _ hsp.ne'
  have hw := weight_bound S h (↑k * u) T B.card q hmono hbp.le hqp.le hs
    (fun v hv => Nat.cast_le.mpr (hmax _ (valid v hv))) k F hF
  apply le_of_mul_le_mul_right _ (pow_pos hqp t)
  calc
    (F.card : ℝ) * q ^ t = ∑ _w ∈ F, q ^ t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ F, q ^ expensive h T w :=
      sum_le_sum (fun w hw => pow_le_pow_of_le_one hqp.le hq (bound w hw))
    _ ≤ (2 * (B.card : ℝ)) ^ k := hw
    _ = 2 ^ k * (S.card : ℝ) ^ t * (B.card : ℝ) ^ (k - t) * q ^ t := by
      rw [mul_pow, show (B.card : ℝ) ^ k = (B.card : ℝ) ^ t * (B.card : ℝ) ^ (k - t) by
        rw [← pow_add, Nat.add_sub_of_le ht.le]]
      conv_lhs => rhs; lhs; rw [← hs, mul_pow]
      ring

end
end Reduction
