import Reduction.Noise
import Reduction.Good
import Reduction.Represent

/-! Combining dependent rows with a fresh independent mask on each row. -/
noncomputable section
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Many Real
open Finset Projections.Dilate.Gibbs
open scoped Classical
namespace Reduction
variable {G : Type} [AddCommGroup G] {k : ℕ}
local notation "Law" => Projections.Dilate.Dist G

def row (P : Law) (a : Fin k → ℤ) := ((primal a P).cv P).H - P.H

lemma row_ofFn (P : Law) (a : Fin k → ℤ) : row P a = costAt P (List.ofFn a) := by
  suffices ∀ (l : List ℤ) (k : ℕ) (a : Fin k → ℤ), l = List.ofFn a →
      row P a = costAt P l from this _ _ _ rfl
  intro l k a e
  have hl : l.length = k := by rw [e,List.length_ofFn]
  subst k
  have : l.get = a := List.ofFn_injective ((List.ofFn_get l).trans e)
  rw [← this,row,cv_comm,primal_base,costAt]

lemma row_zero (P : Law) : row P (fun _ : Fin k => 0) = 0 := by
  have h : primal (fun _ : Fin k => 0) P = point 0 := by
    ext f
    simp [primal,ev_map,lin,ev_const,ev_point]
  rw [row,h,zero_cv,sub_self]

lemma row_add (P : Law) (a b : Fin k → ℤ) (z : ℤ) :
    row P (fun i => a i + z * b i) ≤ row P a + gainAt P P (-z) + row P b := by
  have h := background (iid (Fin k) P) P P (lin a) (lin b) (-z)
  have e : (fun x : Fin k → G => lin a x - (-z) • lin b x) =
      lin (fun i => a i + z * b i) := by
    funext x
    simp [lin,neg_smul,smul_sum,add_smul,mul_smul,sum_add_distrib]
  rw [e] at h
  have h' := H_cv_mono P (primal a P) (P.sc (-z))
  rw [cv_comm P (primal a P)] at h'
  unfold row gainAt primal
  unfold primal at h'
  linarith only [h,h']

lemma row_sum {ι : Type} (P : Law) (s : Finset ι) (z : ι → ℤ)
    (b : ι → Fin k → ℤ) {U V : ℝ}
    (hz : ∀ j ∈ s, gainAt P P (-z j) ≤ U) (hb : ∀ j ∈ s, row P (b j) ≤ V) :
    row P (fun i => ∑ j ∈ s, z j * b j i) ≤ s.card * (U+V) := by
  induction s using Finset.induction_on with
  | empty => simp [row_zero]
  | @insert j s hj ih =>
    have ha := ih (fun t ht => hz t (mem_insert_of_mem ht))
      (fun t ht => hb t (mem_insert_of_mem ht))
    have h := row_add P (fun i => ∑ t ∈ s, z t * b t i) (b j) (z j)
    simp_rw [sum_insert hj, add_comm (z j * _)]
    rw [card_insert_of_notMem hj,Nat.cast_succ]
    linarith only [h,ha,hz j (mem_insert_self _ _),hb j (mem_insert_self _ _)]


lemma row_bound (P : Law) (l : List ℤ) (a : Fin k → ℤ) {T : ℝ}
    (h : ∀ i, gainAt P (roll P P l) (a i) ≤ T) :
    row P a ≤ costAt P l + k*T := by
  let N := roll P P l
  let w := List.ofFn a
  have hh := many P N w (T := T) (by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact h i)
  rw [show w.length = k from List.length_ofFn] at hh
  have inc : (roll P P w).H ≤ (roll P N w).H := by
    have eq : N = (roll P (point 0) l).cv P := by
      rw [cv_comm,← roll_left,cv_zero]
    rw [eq,roll_left]
    exact H_cv_right _ _
  rw [row_ofFn,costAt,costAt]
  change (roll P P w).H - P.H ≤ N.H - P.H + _
  linarith only [hh,inc]

lemma cheap_row (P : Law) (l : List ℤ) (a : Fin k → ℤ) {B : Finset ℤ}
    {T δ : ℝ} (hT : 0 ≤ T) (hd : d P P ≤ δ)
    (hc : ∀ b ∈ B, costAt P (b::l) - costAt P l ≤ T)
    (ha : ∀ i, Allowed B (a i)) :
    row P a ≤ costAt P l + k*(δ+2*T) := by
  have dd : (P.cv P).H - P.H ≤ δ := by
    unfold d M at hd
    linarith only [hd]
  have hb (b) (h : b ∈ B) : gainAt P (roll P P l) b ≤ T := by
    have h' := hc b h
    rw [costAt, costAt, roll,cv_comm] at h'
    unfold gainAt
    linarith only [h']
  apply row_bound
  intro i
  rcases ha i with h|h|⟨x,hx,y,hy,h⟩
  · rw [h,gainAt,sc_zero,cv_zero,sub_self]
    have := (d_nonneg P P).trans hd
    positivity
  · have e := diminish P P (roll P (point 0) l) 1
    rw [← roll_left, cv_zero] at e
    have ee : gainAt P P 1 = (P.cv P).H - P.H := by rw [gainAt,sc_one]
    rw [ee] at e
    rw [h]
    linarith only [e,dd,hT]
  · rw [h]
    linarith only [subtract P (roll P P l) x y, hb x hx,hb y hy,dd]

/-- The only use of injectivity. The cardinality comparison pays k log K once. -/
lemma finish {A : Finset G} (hA : A.Nonempty) (w : List ℤ) (D : ℤ)
    (hinj : Function.Injective (fun x : G => D • x)) {r : ℝ}
    (h : row (Dist.uniform A hA) (fun i => D * w.get i) ≤ (r - w.length) * spread A) :
    ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * doubling A ^ r := by
  let P := Dist.uniform A hA
  have eq : primal (fun i => D * w.get i) P = (primal w.get P).map (fun x => D • x) := by
    rw [primal,primal,Dist.map_map]
    congr 1
    funext x
    simp only [lin,smul_sum,mul_smul]
  change row P _ ≤ _ at h
  rw [row,eq,primal_roll] at h
  have inc := H_cv_left ((primal w.get P).map (fun x => D • x)) P
  rw [H_inj _ hinj,primal_roll] at inc
  have he : P.H = log A.card := H_uniform _ _
  have ht : log (sumset w A).card ≤ (roll P (point 0) w).H + w.length * spread A :=
    log_size w hA
  apply to_power w hA
  linarith only [ht,inc,he,h]

end Reduction
