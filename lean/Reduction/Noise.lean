import Projections.DilateManySets

/-! Common additive noise and coefficient subtraction in arbitrary abelian groups. -/
noncomputable section
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Many Real
open scoped Classical

namespace Reduction
open Finset Projections.Dilate.Gibbs
variable {G : Type} [AddCommGroup G]
local notation "Law" => Projections.Dilate.Dist G

def gainAt (P N : Law) (a : ℤ) := (N.cv (P.sc a)).H - N.H

lemma diminish (P N V : Law) (a : ℤ) :
    gainAt P (N.cv V) a ≤ gainAt P N a :=
  H_cv_mono N V (P.sc a)

lemma nonneg (P N : Law) (a : ℤ) : 0 ≤ gainAt P N a :=
  sub_nonneg.mpr (H_cv_left _ _)

lemma subtract (P N : Law) (a b : ℤ) :
    gainAt P N (a-b) ≤ (P.cv P).H - P.H + gainAt P N a + gainAt P N b := by
  have r := relay (N.prod P) P (fun x => x.1 + a • x.2) Prod.snd b
  have e : (N.prod P).map (fun x => x.1 + a • x.2 - b • x.2) =
      N.cv (P.sc (a-b)) := by
    ext f
    simp only [ev_map,ev_prod,ev_cv,ev_sc,sub_smul,add_sub_assoc]
  have f : (N.prod P).map (fun x => x.1 + a • x.2) = N.cv (P.sc a) := by
    ext g
    simp only [ev_map,ev_prod,ev_cv,ev_sc]
  rw [e,f,map_snd] at r
  unfold gainAt
  linarith only [r, H_cv_mono N (P.sc a) (P.sc b)]

lemma insert_gain (P N : Law) (a : ℤ) (l : List ℤ) :
    (roll P N (a::l)).H - N.H ≤ gainAt P N a + ((roll P N l).H - N.H) := by
  have h := diminish P N (roll P (point 0) l) a
  rw [gainAt,← roll_left,cv_zero] at h
  rw [roll,cv_comm]
  linarith only [h]

lemma many (P N : Law) (l : List ℤ) {T : ℝ}
    (h : ∀ a ∈ l, gainAt P N a ≤ T) :
    (roll P N l).H - N.H ≤ l.length * T := by
  induction l with
  | nil => simp [roll]
  | cons a l ih =>
    rw [List.length_cons,Nat.cast_succ]
    linarith only [h a (by simp), insert_gain P N a l, ih (fun b hb => h b (by simp [hb]))]

variable {α : Type}

lemma background (P : Projections.Dilate.Dist α) (N Q : Law)
    (f g : α → G) (a : ℤ) :
    ((P.map (fun i => f i - a • g i)).cv N).H + Q.H ≤
    (((P.map f).cv N).cv (Q.sc a)).H + ((P.map g).cv Q).H := by
  have h := relay (P.prod N) Q (fun i => f i.1 + i.2) (fun i => g i.1) a
  have e : (P.prod N).map (fun i => f i.1 + i.2 - a • g i.1) =
      (P.map (fun i => f i - a • g i)).cv N := by
    ext φ
    simp only [ev_map,ev_prod,ev_cv,sub_add_eq_add_sub]
  have e' : (P.prod N).map (fun i => f i.1 + i.2) = (P.map f).cv N := by
    ext φ
    simp only [ev_map,ev_prod,ev_cv]
  have e'' : (P.prod N).map (fun i => g i.1) = P.map g := by
    ext φ
    simp only [ev_map,ev_prod,ev_const]
  rw [e,e',e''] at h
  exact h

end Reduction
