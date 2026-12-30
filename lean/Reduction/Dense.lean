import Reduction.Rate
import Reduction.Prime

/-! A dense family of good lists in any abelian group. -/
noncomputable section
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Many Real
open Finset Projections.Dilate.Gibbs
open scoped Classical
namespace Reduction
variable {G : Type} [AddCommGroup G] {A : Finset G} {k : ℕ} {C η : ℝ}
local notation "Law" => Projections.Dilate.Dist G

private lemma short_row (P : Law) (hk : 0 < k) (he : 0 < η) (he1 : η ≤ 1)
    {δ : ℝ} (hd : d P P ≤ δ)
    (v : Fin k → ℤ) (hb : ∀ i, |v i| ≤ (2:ℤ)^⌈6*(k:ℝ)^((1:ℝ)-η)⌉₊ + 2) :
    row P v ≤ (10000/η)*k*δ := by
  rw [row_ofFn,costAt]
  refine (short P _ hk List.length_ofFn he he1 ?_).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hb i

/-- Part 2 of Theorem 1. No restriction on torsion or doubling. -/
theorem abelian (hA : A.Nonempty) (hk : 0 < k) (hC : 0 ≤ C)
    (he : 0 < η) (he1 : η ≤ 1)
    (hcount : (2:ℝ)^((k:ℝ)^2 - (k:ℝ)^((2:ℝ)-η)) ≤ (goodLists A k C).card)
    (w : List ℤ) (hw : w.length = k) (ha : ∀ a ∈ w, |a| ≤ (2:ℤ)^k) :
    ((sumset w A).card:ℝ) ≤ A.card * doubling A ^ (22000 * (1+C+1/η) * k) := by
  subst k
  let P := Dist.uniform A hA
  have hd : d P P ≤ spread A := d_uniform _ _
  have hδ := (d_nonneg P P).trans hd
  obtain ⟨l,hl,B,hB,hcheap,hsize⟩ := select_dense (goodLists A w.length C)
    (costAt P) hk (mul_nonneg hC hδ) (costAt_nil P) (costAt_mono P) (good_cost hA)
    he he1 hcount
  have hn : B.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at hsize
    omega))
  let L : ℕ := 2^w.length
  let R : ℕ := 2^⌈6*(w.length:ℝ)^((1:ℝ)-η)⌉₊
  obtain ⟨m,p,hm,hp,hrep⟩ := prime_cover (two_le hk) hn (by exact_mod_cast hB) hsize
  have decomp (i) : ∃ a x y : ℤ, Allowed B a ∧ |x| ≤ (R:ℤ)+2 ∧ |y| ≤ (R:ℤ)+2 ∧
      w.get i = a + m*x + p*y := by
    obtain ⟨b,hb,c,hc,x,y,hx,hy,h⟩ := hrep _ (by exact_mod_cast ha _ (w.get_mem i))
    exact ⟨_,x,y,Or.inr (Or.inr ⟨b,hb,c,hc,rfl⟩),hx,hy,h⟩
  choose a x y hv using decomp
  have hc := cheap_row P l a (by positivity : 0 ≤ 2*(C*spread A)) hd hcheap (fun i => (hv i).1)
  have hx := short_row P hk he he1 hd x (fun i => by exact_mod_cast (hv i).2.1)
  have hy := short_row P hk he he1 hd y (fun i => by exact_mod_cast (hv i).2.2.1)
  have hb : 2*(L:ℤ) ≤ ((2:ℤ)^w.length)^2 := by
    have hL : 2 ≤ (L:ℤ) := by exact_mod_cast two_le hk
    rw [show (2:ℤ)^w.length = L by unfold L; norm_cast,sq]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have hm' := one_cost P hk hd (hm.trans hb)
  have hp' := one_cost P hk hd (hp.trans hb)
  have h₁ := row_add P a x m
  have h₂ := row_add P (fun i => a i + m * x i) y p
  apply finish hA w 1 (by simp [Function.Injective])
  simp only [one_mul]
  rw [show w.get = _ from funext (fun i => (hv i).2.2.2)]
  apply h₂.trans
  apply (add_le_add (add_le_add h₁ hp') hy).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add hc hm') hx) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hl le_rfl) le_rfl) le_rfl) le_rfl) le_rfl).trans
  rw [← sub_nonneg]
  ring_nf
  positivity

end Reduction
