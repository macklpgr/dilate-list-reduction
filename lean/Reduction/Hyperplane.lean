import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic

open Finset
namespace Reduction

variable {n L : ℕ}

/-- The least positive linear combination generates all the coordinates. -/
private lemma leastDot (v : Fin n → ℤ) (hv : ∃ i, v i ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ (∀ i, (g : ℤ) ∣ v i) ∧
      ∃ w : Fin n → ℤ, ∑ i, w i * v i = (g : ℤ) := by
  classical
  let P (s : ℕ) := 0 < s ∧ ∃ w : Fin n → ℤ, ∑ i, w i * v i = (s : ℤ)
  have ex : ∃ s, P s := by
    obtain ⟨j,hj⟩ := hv
    refine ⟨(v j).natAbs, Int.natAbs_pos.mpr hj, fun i => if i = j then (v j).sign else 0, ?_⟩
    simp [ite_mul, Int.sign_mul_self]
  let g := Nat.find ex
  obtain ⟨hg,w,hw⟩ : P g := Nat.find_spec ex
  refine ⟨g,hg,?_,w,hw⟩
  intro j
  by_contra h
  let r := v j % (g : ℤ)
  have hp : 0 < (g : ℤ) := by omega
  have hr : 0 < r := lt_of_le_of_ne (Int.emod_nonneg _ hp.ne')
    (Ne.symm (mt Int.dvd_iff_emod_eq_zero.mpr h))
  have hs : r < g := Int.emod_lt_of_pos _ hp
  have hP : P r.toNat := by
    refine ⟨by omega, fun i => (if i = j then 1 else 0) - v j / g * w i, ?_⟩
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true, mul_assoc, ← mul_sum, hw, Int.toNat_of_nonneg hr.le]
    rw [mul_comm]
    unfold r
    exact sub_eq_of_eq_add (Int.emod_add_mul_ediv _ _).symm
  have : g ≤ r.toNat := Nat.find_min' ex hP
  omega

/-- Reduce the coefficients of an integer linear form without changing its residue. -/
private lemma dotMod (v w : Fin n → ℤ) (R a : ℤ) :
    (∑ i, (a * w i % R) * v i) ≡ a * (∑ i, w i * v i) [ZMOD R] := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  suffices ∀ s : Finset (Fin n),
      (∑ i ∈ s, (a * w i % R) * v i) ≡ (∑ i ∈ s, a * w i * v i) [ZMOD R] from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact ((Int.mod_modEq _ _).mul_right _).add ih

/-- Distinct residues times the gcd, followed by a shift in the largest coordinate,
give distinct integer values of the dot product. -/
private lemma shifts {g q : ℕ} (hg : 0 < g) (v w : Fin n → ℤ)
    (hw : ∑ i, w i * v i = (g : ℤ)) (j : Fin n)
    (hR : |v j| = (g : ℤ) * q) (hpos : 0 < |v j|) (hL : |v j| ≤ (L : ℤ)) :
    ∃ t : Fin L × Fin q → Fin n → ℤ,
      (∀ x i, 0 ≤ t x i ∧ t x i < 2 * (L : ℤ)) ∧
      Function.Injective (fun x => ∑ i, t x i * v i) := by
  let R := |v j|
  let u (a : Fin q) (i : Fin n) := ((a.val : ℤ) * w i) % R
  let t (x : Fin L × Fin q) (i : Fin n) :=
    u x.2 i + if i = j then (x.1.val : ℤ) else 0
  refine ⟨t, ?_, ?_⟩
  · intro x i
    have hlo : 0 ≤ u x.2 i := Int.emod_nonneg _ hpos.ne'
    have hhi : u x.2 i < |v j| := Int.emod_lt_of_pos _ hpos
    dsimp only [t]
    split <;> omega
  have eval (b : Fin L) (a : Fin q) :
      (∑ i, t (b,a) i * v i) = (∑ i, u a i * v i) + b.val * v j := by
    simp [t,add_mul,sum_add_distrib,ite_mul]
  have mod_res (b : Fin L) (a : Fin q) :
      (∑ i, t (b,a) i * v i) % R = (a.val : ℤ) * g := by
    have hd : R ∣ v j := by
      dsimp [R]
      rw [← Int.natCast_natAbs, Int.natAbs_dvd]
    have hmod := (dotMod v w R a.val).add (dvd_mul_of_dvd_right hd (b.val : ℤ)).modEq_zero_int
    rw [hw, add_zero] at hmod
    rw [eval, hmod.eq]
    apply Int.emod_eq_of_lt
    · exact mul_nonneg (by omega) (by omega)
    · rw [show R = (g : ℤ) * q from hR, mul_comm]
      exact mul_lt_mul_of_pos_left (by omega) (by omega)
  rintro ⟨b,a⟩ ⟨d,c⟩ he
  have hr := congrArg (fun z => z % R) he
  change (∑ i, t (b,a) i * v i) % R = (∑ i, t (d,c) i * v i) % R at hr
  rw [mod_res, mod_res] at hr
  have hac : a = c := by
    have := mul_right_cancel₀ (show (g : ℤ) ≠ 0 by omega) hr
    omega
  subst c
  change (∑ i, t (b,a) i * v i) = (∑ i, t (d,a) i * v i) at he
  rw [eval, eval] at he
  have := mul_right_cancel₀ (abs_pos.mp hpos) (add_left_cancel he)
  have hbd : b = d := by omega
  rw [hbd]

/-- Translate the zero fibre by each shift. The translates have disjoint dot
products and all lie in the box with side length 3L. -/
private lemma pack {q : ℕ} (v : Fin n → ℤ) (t : Fin L × Fin q → Fin n → ℤ)
    (ht : ∀ x i, 0 ≤ t x i ∧ t x i < 2 * (L : ℤ))
    (hi : Function.Injective (fun x => ∑ i, t x i * v i)) :
    ((univ : Finset (Fin n → Fin L)).filter (fun m => ∑ i, ((m i).val : ℤ) * v i = 0)).card
      * L * q ≤ (3 * L)^n := by
  let Z := (univ : Finset (Fin n → Fin L)).filter (fun m => ∑ i, ((m i).val : ℤ) * v i = 0)
  let f (z : Z × (Fin L × Fin q)) (i : Fin n) : Fin (3 * L) :=
    ⟨(z.1.val i).val + (t z.2 i).toNat, by
      have := ht z.2 i
      omega⟩
  have val (z : Z × (Fin L × Fin q)) (i : Fin n) :
      ((f z i).val : ℤ) = ((z.1.val i).val : ℤ) + t z.2 i := by
    simp [f, Int.toNat_of_nonneg (ht z.2 i).1]
  have ev (z : Z × (Fin L × Fin q)) :
      (∑ i, ((f z i).val : ℤ) * v i) = ∑ i, t z.2 i * v i := by
    simp only [val, add_mul, sum_add_distrib, (mem_filter.mp z.1.property).2, zero_add]
  have inj : Function.Injective f := by
    rintro ⟨m,x⟩ ⟨w,y⟩ he
    have hxy : x = y := hi ((ev (m,x)).symm.trans (by rw [he, ev]))
    subst y
    suffices m = w by rw [this]
    apply Subtype.ext
    funext i
    have h := val (m,x) i
    rw [he, val] at h
    exact Fin.ext (Int.ofNat_inj.mp (add_right_cancel h).symm)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at h
  exact h

/-- For nonzero v, q is the largest coordinate magnitude after division by
the common gcd g. At most a fraction 3^n/(Lq) of the multiplier box gives zero. -/
theorem hyperplane {n L M : ℕ} (hL : M ≤ L) (v : Fin n → ℤ) (hv : ∃ i, v i ≠ 0)
    (hbound : ∀ i, |v i| ≤ (M:ℤ)) :
    ∃ g q : ℕ, 0 < g ∧ 0 < q ∧ g*q ≤ M ∧
      (∀ i, (g:ℤ) ∣ v i ∧ |v i| ≤ (g:ℤ)*q) ∧
      (((Finset.univ : Finset (Fin n → Fin L)).filter
        (fun m => ∑ i, ((m i).val:ℤ) * v i = 0)).card:ℝ) * L * q ≤ (3*(L:ℝ))^n := by
  obtain ⟨g,hg,hd,w,hw⟩ := leastDot v hv
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun j => |v j|) ⟨i,mem_univ _⟩
  have hp := (abs_pos.mpr hi).trans_le (hj i (mem_univ _))
  obtain ⟨q,hq⟩ := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hd j))
  have hr : |v j| = (g : ℤ) * q := by rw [← Int.natCast_natAbs, hq, Nat.cast_mul]
  have hm : g * q ≤ M := by
    exact_mod_cast hr.ge.trans (hbound j)
  have hq' : 0 < q := Nat.pos_of_ne_zero fun e => by simp [hr,e] at hp
  refine ⟨g,q,hg,hq',hm,fun l => ⟨hd l,(hj l (mem_univ _)).trans_eq hr⟩,?_⟩
  obtain ⟨t,ht,hit⟩ := shifts hg v w hw j hr hp ((hbound j).trans (Int.ofNat_le.mpr hL))
  exact_mod_cast pack v t ht hit

end Reduction
