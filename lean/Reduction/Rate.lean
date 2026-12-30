import Reduction.Rows
import Reduction.Selection
import Reduction.Short

/-! Positive rate for integer sets and for groups without small torsion. -/
noncomputable section
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Many Real
open Finset Projections.Dilate.Gibbs
open scoped Classical
namespace Reduction
variable {G : Type} [AddCommGroup G] {A : Finset G} {k : ℕ} {C c : ℝ}
local notation "Law" => Projections.Dilate.Dist G

def rateFactor (c : ℝ) : ℝ :=
  1 + 8000/c + rowCount ⌈16/c⌉₊ * (1002 + 8/c)

lemma two_le (hk : 0 < k) : 2 ≤ (2:ℕ)^k := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k from hk)

lemma one_cost (P : Law) (hk : 0 < k) {δ : ℝ} (hd : d P P ≤ δ) {z : ℤ}
    (hz : |z| ≤ ((2:ℤ)^k)^2) : gainAt P P (-z) ≤ 1000*k*δ := by
  exact (single P hk (-z) (by rwa [abs_neg])).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

private lemma small_length (P : Law) (hk : 0 < k) {δ : ℝ} (hd : d P P ≤ δ)
    (hc : 0 < c) (hs : c*k < 8) (a : Fin k → ℤ) (ha : ∀ i, |a i| ≤ (2:ℤ)^k) :
    row P a ≤ (8000/c)*k*δ := by
  have hδ := (d_nonneg P P).trans hd
  have ht : (1000:ℝ)*k ≤ 8000/c := (le_div_iff₀ hc).mpr (by linarith only [hs])
  have hb (i) : gainAt P (roll P P []) (a i) ≤ 1000*k*δ := by
    have hh : |a i| ≤ ((2:ℤ)^k)^2 := (ha i).trans (by
      simpa using pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n:=k))
        (by decide : 1 ≤ 2))
    simpa only [neg_neg,roll] using one_cost P hk hd (z:=-a i) (by rwa [abs_neg])
  have h := row_bound P [] a hb
  rw [costAt_nil,zero_add] at h
  linarith only [h,mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ k*δ by positivity)]


/-- A fixed k only requires injectivity of the positive dilations below 2^k. -/
theorem positive_rate (hA : A.Nonempty) (hk : 0 < k)
    (hinj : ∀ D : ℕ, 0 < D → D < 2^k → Function.Injective (fun x : G => (D:ℤ) • x))
    (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcount : (2:ℝ) ^ (c * (k:ℝ)^2) ≤ (goodLists A k C).card)
    (w : List ℤ) (hw : w.length = k) (ha : ∀ a ∈ w, |a| ≤ (2:ℤ)^k) :
    ((sumset w A).card:ℝ) ≤ A.card * doubling A ^ (rateFactor c * (1+C) * k) := by
  subst k
  let P := Dist.uniform A hA
  have hd : d P P ≤ spread A := d_uniform _ _
  have hδ := (d_nonneg P P).trans hd
  have ha' (i) := ha _ (w.get_mem i)
  by_cases hs : c*w.length < 8
  · apply finish hA w 1 (by simp [Function.Injective])
    simp only [one_mul]
    apply (small_length P hk hd hc hs w.get ha').trans
    rw [rateFactor,← sub_nonneg]
    ring_nf
    positivity
  obtain ⟨l,hl,B,hB,hcheap,hsize⟩ := select_rate (goodLists A w.length C)
    (costAt P) hk (mul_nonneg hC hδ) (costAt_nil P) (costAt_mono P) (good_cost hA)
    hc hc1 (le_of_not_gt hs) hcount
  let n := ⌈16/c⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨D,s,z,b,hD,hDL,hcard,hz,hb,heq⟩ := represent hn (two_le hk)
    (B:=B) (by exact_mod_cast hB) hsize w.get (by exact_mod_cast ha')
  apply finish hA w D (hinj D hD hDL)
  rw [funext heq]
  have hz' (j) (hj : j ∈ s) := one_cost P hk hd (z:=z j) (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz j hj)
  have hb' (j) (hj : j ∈ s) :=
    cheap_row P l (b j) (by positivity : 0 ≤ (4/c)*(C*spread A)) hd hcheap (hb j hj)
  apply (row_sum P s z b hz' hb').trans
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (add_le_add hl le_rfl)) (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans
  rw [rateFactor,← sub_nonneg]
  unfold n
  ring_nf
  positivity

/-- Part 1 of Theorem 1. -/
theorem torsion_free [IsAddTorsionFree G] (hA : A.Nonempty) (hk : 0 < k)
    (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcount : (2:ℝ) ^ (c * (k:ℝ)^2) ≤ (goodLists A k C).card)
    (w : List ℤ) (hw : w.length = k) (ha : ∀ a ∈ w, |a| ≤ (2:ℤ)^k) :
    ((sumset w A).card:ℝ) ≤ A.card * doubling A ^ (rateFactor c * (1+C) * k) :=
  positive_rate hA hk (fun _ h _ => zsmul_right_injective (by omega))
    hC hc hc1 hcount w hw ha

/-- The integer specialization, including both signed endpoints. -/
theorem integer {A : Finset ℤ} (hA : A.Nonempty) (hk : 0 < k)
    (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcount : (2:ℝ) ^ (c * (k:ℝ)^2) ≤ (goodLists A k C).card)
    (w : List ℤ) (hw : w.length = k) (ha : ∀ a ∈ w, |a| ≤ (2:ℤ)^k) :
    ((sumset w A).card:ℝ) ≤ A.card * doubling A ^ (rateFactor c * (1+C) * k) :=
  torsion_free hA hk hC hc hc1 hcount w hw ha

end Reduction
