import Projections.DilateManySets

open Finset
namespace Reduction

/-- Different centres give disjoint translates of S. -/
private def separated (W S : Finset ℤ) : Prop :=
  ∀ w ∈ W, ∀ u ∈ W, ∀ x ∈ S, ∀ y ∈ S, w + x = u + y → w = u

private lemma maximalCentres (I S : Finset ℤ) (hne : S.Nonempty) :
    ∃ W : Finset ℤ, W ⊆ I ∧ separated W S ∧
      ∀ z ∈ I, ∃ w ∈ W, ∃ x ∈ S, ∃ y ∈ S, z = w + (x-y) := by
  classical
  let A := I.powerset.filter (fun W => separated W S)
  have hA : A.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset I),by simp [separated]⟩⟩
  obtain ⟨W,hw,hmax⟩ := A.exists_max_image Finset.card hA
  obtain ⟨hi,hs⟩ := mem_filter.mp hw
  have hsub := mem_powerset.mp hi
  refine ⟨W,hsub,hs,?_⟩
  intro z hz
  by_cases hzw : z ∈ W
  · obtain ⟨x,hx⟩ := hne
    exact ⟨z,hzw,x,hx,x,hx,by simp⟩
  by_contra h
  have hsep : separated (insert z W) S := by
    intro w hw u hu x hx y hy he
    rcases mem_insert.mp hw with rfl|hw' <;> rcases mem_insert.mp hu with rfl|hu'
    · rfl
    · exact False.elim (h ⟨u,hu',y,hy,x,hx,by omega⟩)
    · exact False.elim (h ⟨w,hw',x,hx,y,hy,by omega⟩)
    · exact hs w hw' u hu' x hx y hy he
  have ha : insert z W ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz hsub),hsep⟩
  have := hmax _ ha
  rw [card_insert_of_notMem hzw] at this
  omega

private lemma packingBound {n L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    {S W : Finset ℤ} (hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ (n:ℤ)*L*M)
    (hW : W ⊆ Icc (-(L : ℤ)) L) (hs : separated W S) :
    W.card * S.card ≤ (n+3) * (L*M) := by
  let I := Icc (-(L : ℤ)) ((n:ℤ)*L*M + L)
  have hc : (W ×ˢ S).card ≤ I.card := by
    apply card_le_card_of_injOn (fun p : ℤ × ℤ => p.1 + p.2)
    · intro p hp
      obtain ⟨hw,hx⟩ := mem_product.mp hp
      have h1 := mem_Icc.mp (hW hw)
      have h2 := hS _ hx
      exact mem_Icc.mpr (by dsimp; omega)
    · rintro ⟨w,x⟩ hw ⟨u,y⟩ hu he
      obtain ⟨hw,hx⟩ := mem_product.mp hw
      obtain ⟨hu,hy⟩ := mem_product.mp hu
      have hh : w = u := hs w hw u hu x hx y hy he
      change w + x = u + y at he
      subst u
      exact Prod.ext rfl (add_left_cancel he)
  rw [card_product] at hc
  apply hc.trans
  rw [show I = Icc (-(L : ℤ)) ((n:ℤ)*L*M + L) from rfl, Int.card_Icc, Int.toNat_le]
  have hml : (L : ℤ) ≤ (L : ℤ) * M := by
    simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ M by omega) (Int.natCast_nonneg L)
  push_cast
  rw [add_mul, ← mul_assoc]
  omega

/-- A maximal packing covers the signed interval by differences of S, with
a number of centres bounded independently of the interval length. -/
theorem centres {n L M : ℕ} (hL : 0 < L) (hM : 0 < M) {S : Finset ℤ}
    (hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ (n:ℤ)*L*M) (hsize : L*M ≤ S.card * (325 * 3^n)) :
    ∃ W : Finset ℤ, W.card ≤ (n+3)*(325*3^n) ∧ (∀ w ∈ W, |w| ≤ (L:ℤ)) ∧
      ∀ z : ℤ, |z| ≤ (L:ℤ) → ∃ w ∈ W, ∃ x ∈ S, ∃ y ∈ S, z = w + (x-y) := by
  have hp := Nat.mul_pos hL hM
  have hne : S.Nonempty := by
    apply card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hsize
    omega
  obtain ⟨W,hW,hs,cover⟩ := maximalCentres (Icc (-(L : ℤ)) L) S hne
  refine ⟨W,?_,fun w hw => abs_le.mpr (mem_Icc.mp (hW hw)),
    fun z hz => cover z (mem_Icc.mpr (abs_le.mp hz))⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    W.card * (L*M) ≤ W.card * (S.card * (325 * 3^n)) := Nat.mul_le_mul_left _ hsize
    _ = W.card * S.card * (325 * 3^n) := (mul_assoc _ _ _).symm
    _ ≤ (n+3) * (L*M) * (325 * 3^n) := Nat.mul_le_mul_right _ (packingBound hL hM hS hW hs)
    _ = (n+3) * (325*3^n) * (L*M) := mul_right_comm _ _ _

end Reduction
