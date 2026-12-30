import Reduction.Collision
import Reduction.Centres
import Reduction.Normalize

open Finset
namespace Reduction

def Allowed (B : Finset ℤ) (b : ℤ) : Prop :=
  b = 0 ∨ b = 1 ∨ ∃ x ∈ B, ∃ y ∈ B, b = x - y

def rowCount (n : ℕ) := n + (n+3)*(325*3^n)

private lemma dot_range {n L M : ℕ} (m : Fin n → Fin L) {E : Finset ℤ}
    (hE : ∀ e ∈ E, 0 ≤ e ∧ e < (M:ℤ)) :
    ∀ s ∈ (box n E).image (dot m), 0 ≤ s ∧ s ≤ (n:ℤ)*L*M := by
  intro s hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  have hb (i : Fin n) := hE (x i) (Fintype.mem_piFinset.mp hx i)
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (hb i).1
  · have hh (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
        ((m i).val : ℤ) * x i ≤ (L:ℤ)*M :=
      mul_le_mul (by omega) (hb i).2.le (hb i).1 (Int.natCast_nonneg L)
    simpa only [dot,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] using
      sum_le_card_nsmul _ _ _ hh

/-- The first n rows use differences from the alphabet. The remaining
rows select one of the common translation centres at each position. -/
theorem represent {n k L : ℕ} (hn : 0 < n) (hL : 2 ≤ L) {B : Finset ℤ}
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b < (L:ℤ)) (hsize : L^8 ≤ B.card^n)
    (a : Fin k → ℤ) (ha : ∀ i, |a i| ≤ (L:ℤ)) :
    ∃ (D : ℕ) (s : Finset (Fin n ⊕ ℤ)) (z : (Fin n ⊕ ℤ) → ℤ)
      (b : (Fin n ⊕ ℤ) → Fin k → ℤ), 0 < D ∧ D < L ∧ s.card ≤ rowCount n ∧
      (∀ j ∈ s, |z j| ≤ (L:ℤ)^2) ∧ (∀ j ∈ s, ∀ i, Allowed B (b j i)) ∧
      ∀ i, (D:ℤ)*a i = ∑ j ∈ s, z j * b j i := by
  classical
  obtain ⟨r,D,M,E,hD,hDL,hM,hML,hE,hcard,hreg⟩ := normalize hL hB hsize
  have hE' (e : ℤ) (he : e ∈ E) : 0 ≤ e ∧ e < (M:ℤ) :=
    ⟨(hE e he).1,(hE e he).2.1⟩
  obtain ⟨m,hm⟩ := many_values hn hM hML hE' hcard hreg
  obtain ⟨W,hw,hwL,cover⟩ := centres (by omega : 0 < L) hM (dot_range m hE') hm
  have decomp (i : Fin k) : ∃ (w : ℤ) (x y : Fin n → ℤ),
      w ∈ W ∧ x ∈ box n E ∧ y ∈ box n E ∧ a i = w + (dot m x - dot m y) := by
    obtain ⟨w,hmem,x,hx,y,hy,he⟩ := cover (a i) (ha i)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact ⟨w,v,u,hmem,hv,hu,he⟩
  choose w x y h using decomp
  let z : (Fin n ⊕ ℤ) → ℤ := Sum.elim (fun j => ((m j).val:ℤ)) (fun t => (D:ℤ)*t)
  let b : (Fin n ⊕ ℤ) → Fin k → ℤ := Sum.elim
    (fun j i => (D:ℤ)*(x i j - y i j)) (fun t i => if t = w i then 1 else 0)
  refine ⟨D,univ.disjSum W,z,b,hD,hDL,?_,?_,?_,?_⟩
  · rw [card_disjSum,card_univ,Fintype.card_fin,rowCount]
    exact Nat.add_le_add_left hw n
  · intro j hj
    cases j with
    | inl j =>
      change |((m j).val:ℤ)| ≤ (L:ℤ)^2
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      have hl : (L:ℤ) ≤ (L:ℤ)^2 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ (L:ℤ) by omega) (show 1 ≤ 2 by decide)
      exact le_trans (by omega) hl
    | inr t =>
      change |(D:ℤ)*t| ≤ (L:ℤ)^2
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D), sq]
      exact mul_le_mul (by omega) (hwL _ (inr_mem_disjSum.mp hj)) (abs_nonneg _) (by omega)
  · intro j _ i
    cases j with
    | inl j =>
      have hx := (hE _ (Fintype.mem_piFinset.mp (h i).2.1 j)).2.2
      have hy := (hE _ (Fintype.mem_piFinset.mp (h i).2.2.1 j)).2.2
      exact Or.inr (Or.inr ⟨_,hx,_,hy,by simp [b,mul_sub]⟩)
    | inr t =>
      by_cases ht : t = w i
      · exact Or.inr (Or.inl (by simp [b,ht]))
      · exact Or.inl (by simp [b,ht])
  · intro i
    rw [sum_disjSum, (h i).2.2.2]
    simp only [z,b,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_one,mul_zero,sum_ite_eq',
      if_pos (h i).1]
    rw [mul_add,add_comm, dot, dot, ← sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring

end Reduction
