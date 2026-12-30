import Projections.DilateManySets
import Reduction.Hyperplane

/-! Counting coincidences in the normalized progression. -/
noncomputable section
open Finset
open scoped Classical
namespace Reduction

variable {n L M : ℕ}

def box (n : ℕ) (E : Finset ℤ) := Fintype.piFinset (fun _ : Fin n => E)

@[simp] lemma box_card (n : ℕ) (E : Finset ℤ) : (box n E).card = E.card^n := by
  simp [box, Fintype.card_piFinset]

def dot (m : Fin n → Fin L) (x : Fin n → ℤ) : ℤ := ∑ i, ((m i).val : ℤ) * x i

private def near (E : Finset ℤ) (y : Fin n → ℤ) (g q : ℕ) :=
  Fintype.piFinset fun i => E.filter fun e => (g:ℤ) ∣ e - y i ∧ |e - y i| ≤ (g:ℤ)*q

def Regular (n M : ℕ) (E : Finset ℤ) : Prop :=
  ∀ (z : ℤ) (g q : ℕ), 0 < g → 0 < q →
    ((E.filter (fun e => (g:ℤ) ∣ e - z ∧ |e - z| ≤ (g:ℤ)*q)).card)^n * M^4 ≤
    E.card^n * (3*q)^4

private lemma near_card {E : Finset ℤ} (hn : 0 < n) (hM : 0 < M)
    (hspread : Regular n M E) (y : Fin n → ℤ) {g t : ℕ} (hg : 0 < g)
    (ht : 0 < t) (ht' : t ≤ M) :
    ((near E y g (M/t)).card:ℝ) * (t:ℝ)^4 ≤ ((box n E).card:ℝ) * 81 := by
  let F (i : Fin n) := E.filter fun e => (g:ℤ) ∣ e - y i ∧ |e - y i| ≤ (g:ℤ)*(M/t)
  have h : (near E y g (M/t)).card * t^4 ≤ (box n E).card * 81 := by
    rw [near, Fintype.card_piFinset, box_card]
    change (∏ i, (F i).card) * t^4 ≤ _
    obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => (F j).card) ⟨⟨0,hn⟩,mem_univ _⟩
    have hprod : (∏ j, (F j).card) ≤ (F i).card^n := by
      simpa using prod_le_prod' hi
    apply le_of_mul_le_mul_right _ (pow_pos hM 4)
    calc
      _ ≤ ((F i).card^n * M^4) * t^4 := by
          rw [mul_right_comm]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hprod)
      _ ≤ (E.card^n * (3*(M/t))^4) * t^4 :=
        Nat.mul_le_mul_right _ (hspread (y i) g _ hg (Nat.div_pos ht' ht))
      _ = E.card^n * 81 * ((M/t)*t)^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 4)
  exact_mod_cast h

private lemma series (M : ℕ) :
    (∑ i ∈ range M, (1:ℝ)/((i:ℝ)+1)^2) ≤ 2 := by
  let f (i : ℕ) : ℝ := -2 / ((i:ℝ)+1)
  have h (i : ℕ) (_ : i ∈ range M) : 1/((i:ℝ)+1)^2 ≤ f (i+1) - f i := by
    simp only [f, Nat.cast_add, Nat.cast_one]
    field_simp
    linarith
  apply (sum_le_sum h).trans
  rw [sum_range_sub]
  simp only [f, Nat.cast_zero, zero_add, div_one]
  have hneg : -2 / ((M:ℝ)+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  linarith only [hneg]


private def term (M : ℕ) (E : Finset ℤ) (y x : Fin n → ℤ) (i j : ℕ) : ℝ :=
  if x ∈ near E y (j+1) (M/(i+1)) then 2*((i:ℝ)+1) else 0

private lemma term_nn (M : ℕ) (E : Finset ℤ) (y x : Fin n → ℤ) (i j : ℕ) :
    0 ≤ term M E y x i j := by unfold term; split <;> positivity

private lemma term_sum {E : Finset ℤ} (hn : 0 < n) (hM : 0 < M)
    (hspread : Regular n M E) (y : Fin n → ℤ) :
    (∑ x ∈ box n E, ∑ i ∈ range M, ∑ j ∈ range (i+1), term M E y x i j) ≤
      324 * (box n E).card := by
  let X := box n E
  rw [sum_comm]
  have aux (i : ℕ) (hi : i ∈ range M) :
      (∑ x ∈ X, ∑ j ∈ range (i+1), term M E y x i j) ≤
        (162 * X.card) * (1/((i:ℝ)+1)^2) := by
    rw [sum_comm]
    have each (j : ℕ) (_ : j ∈ range (i+1)) :
        (∑ x ∈ X, term M E y x i j) ≤ (162 * X.card) / ((i:ℝ)+1)^3 := by
      unfold term
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      let F := near E y (j+1) (M/(i+1))
      have le : (X.filter fun x => x ∈ F).card ≤ F.card :=
        card_le_card fun _ hx => (mem_filter.mp hx).2
      have nearle := near_card hn hM hspread y (Nat.succ_pos j)
        (Nat.succ_pos i) (mem_range.mp hi)
      rw [Nat.cast_succ] at nearle
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (F.card:ℝ) * (2*((i:ℝ)+1)) * ((i:ℝ)+1)^3 := by gcongr
        _ = (F.card:ℝ) * ((i:ℝ)+1)^4 * 2 := by ring
        _ ≤ _ := by unfold X F; linarith only [nearle]
    apply (sum_le_sum each).trans
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    apply le_of_eq
    field_simp
  apply (sum_le_sum aux).trans
  rw [← mul_sum]
  convert mul_le_mul_of_nonneg_left (series M) (show (0:ℝ) ≤ 162 * X.card by positivity)
    using 1
  unfold X
  ring

private def hits (L : ℕ) (x y : Fin n → ℤ) : ℝ :=
  ((univ : Finset (Fin n → Fin L)).filter (fun m => dot m x = dot m y)).card

private lemma point_bound {E : Finset ℤ} (hM : 0 < M) (hl : M ≤ L)
    (hE : ∀ e ∈ E, 0 ≤ e ∧ e < (M:ℤ))
    {y x : Fin n → ℤ} (hy : y ∈ box n E) (hx : x ∈ box n E) :
    hits L x y * L * M ≤ (3*(L:ℝ))^n *
      ((if x = y then (L:ℝ)*M else 0) +
        ∑ i ∈ range M, ∑ j ∈ range (i+1), term M E y x i j) := by
  have nn i := sum_nonneg (s := range (i+1)) (fun j _ => term_nn M E y x i j)
  by_cases he : x = y
  · subst x
    have hl' : (L:ℝ)^n ≤ (3*(L:ℝ))^n := by gcongr; linarith
    have hh : hits L y y = (L:ℝ)^n := by simp [hits]
    rw [hh,if_pos rfl]
    rw [mul_assoc]
    exact mul_le_mul hl' (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i))
      (by positivity) (by positivity)
  rw [if_neg he,zero_add]
  let v := fun i => x i - y i
  have hv : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact he (funext fun i => sub_eq_zero.mp (h i))
  have vb (i) : |v i| ≤ (M:ℤ) := by
    have h₁ := hE _ (Fintype.mem_piFinset.mp hx i)
    have h₂ := hE _ (Fintype.mem_piFinset.mp hy i)
    unfold v
    rw [abs_le]
    omega
  obtain ⟨g,q,hg,hq,hgq,hv',hc⟩ := hyperplane hl v hv vb
  have heq (m : Fin n → Fin L) :
      (∑ i, ((m i).val:ℤ) * v i = 0) ↔ dot m x = dot m y := by
    simp only [v,mul_sub,sum_sub_distrib,sub_eq_zero,dot]
  simp_rw [heq] at hc
  change hits L x y * L * q ≤ _ at hc
  have ht : g ≤ M/q := (Nat.le_div_iff_mul_le hq).mpr hgq
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show M/q ≠ 0 by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  rw [Nat.succ_eq_add_one] at hi hj
  have hiM : i < M := by have := Nat.div_le_self M q; omega
  have hq' : q ≤ M/(i+1) := by
    rw [← hi,Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact Nat.div_mul_le_self _ _
  have hnear : x ∈ near E y (j+1) (M/(i+1)) := by
    rw [← hj]
    exact Fintype.mem_piFinset.mpr fun a => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp hx a,(hv' a).1,(hv' a).2.trans (by gcongr)⟩
  have ht' : M ≤ q * (2*(i+1)) := by
    have hlt : M < (M/q + 1)*q := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hq
    rw [hi] at hlt
    rw [mul_comm]
    exact hlt.le.trans (Nat.mul_le_mul_right _ (by omega))
  have ht'' : (M:ℝ) ≤ (q:ℝ)*(2*((i:ℝ)+1)) := by exact_mod_cast ht'
  calc
    _ ≤ hits L x y * L * (q*(2*((i:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left ht'' (by unfold hits; positivity)
    _ ≤ (3*(L:ℝ))^n * term M E y x i j := by
      rw [← mul_assoc,term,if_pos hnear]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (single_le_sum (f:=term M E y x i) (fun j _ => term_nn _ _ _ _ _ j)
        (mem_range.mpr (show j < i+1 by omega))).trans
        (single_le_sum (fun i _ => nn i) (mem_range.mpr hiM))


private lemma slice {E : Finset ℤ} (hn : 0 < n) (hM : 0 < M) (hl : M ≤ L)
    (hE : ∀ e ∈ E, 0 ≤ e ∧ e < (M:ℤ)) (hsize : L*M ≤ E.card^n) (hspread : Regular n M E)
    {y : Fin n → ℤ} (hy : y ∈ box n E) :
    ∑ x ∈ box n E, hits L x y * L * M ≤ (3*(L:ℝ))^n * (325*(box n E).card) := by
  have h := sum_le_sum (s:=box n E) (fun x hx => point_bound hM hl hE hy (x := x) hx)
  rw [← mul_sum, sum_add_distrib, sum_ite_eq', if_pos hy] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : (L:ℝ)*M ≤ (box n E).card := by rw [box_card]; exact_mod_cast hsize
  linarith only [hs,term_sum hn hM hspread y]

private def energy {α : Type} (X : Finset α) (f : α → ℤ) : ℝ :=
  ∑ y ∈ X, ∑ x ∈ X, if f x = f y then (1:ℝ) else 0

private lemma support {α : Type} (X : Finset α) (f : α → ℤ) :
    (X.card:ℝ)^2 ≤ ((X.image f).card:ℝ) * energy X f := by
  let w := fun z => ((X.filter fun x => f x = z).card:ℝ)
  have sumw : ∑ z ∈ X.image f, w z = X.card := by
    simpa [w] using sum_fiberwise_of_maps_to (s:=X) (t:=X.image f)
      (g:=f) (fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℝ))
  have sqw : ∑ z ∈ X.image f, w z ^ 2 = energy X f := by
    unfold energy
    rw [← sum_fiberwise_of_maps_to (s:=X) (t:=X.image f)
      (g:=f) (fun x hx => mem_image_of_mem _ hx)]
    apply sum_congr rfl
    intro z _
    rw [sq,show w z * w z = ∑ y ∈ X with f y = z, w z by
      rw [sum_const,nsmul_eq_mul]]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2, ← sum_filter]
    simp [w]
  have h := sum_mul_sq_le_sq_mul_sq (X.image f) (fun _ => (1:ℝ)) w
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sumw,sqw] using h

/-- The t = floor(M/q) layer has at most t possible gcds. Its contribution
after summing over those gcds is at most 162/t² in the normalized count. -/
theorem many_values {E : Finset ℤ} (hn : 0 < n) (hM : 0 < M) (hl : M ≤ L)
    (hE : ∀ e ∈ E, 0 ≤ e ∧ e < (M:ℤ)) (hsize : L*M ≤ E.card^n) (hspread : Regular n M E) :
    ∃ m : Fin n → Fin L, L*M ≤ ((box n E).image (dot m)).card * (325*3^n) := by
  let X := box n E
  let U := (univ : Finset (Fin n → Fin L))
  have hL : 0 < L := hM.trans_le hl
  have hX : 0 < (X.card:ℝ) := by
    rw [Nat.cast_pos,show X = box n E by rfl,box_card]
    exact (Nat.mul_pos hL hM).trans_le hsize
  have total : (∑ m ∈ U, energy X (dot m) * L * M) ≤
      (L:ℝ)^n * ((X.card:ℝ)^2 * (325*3^n)) := by
    simp only [energy, sum_mul]
    rw [sum_comm]
    have hh (y : Fin n → ℤ) (hy : y ∈ X) :
        (∑ m ∈ U, ∑ x ∈ X, (if dot m x = dot m y then (1:ℝ) else 0) * L * M) ≤
          (3*(L:ℝ))^n * (325*X.card) := by
      rw [sum_comm]
      convert slice hn hM hl hE hsize hspread hy using 1
      apply sum_congr rfl
      intro x _
      rw [← sum_mul,← sum_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    apply (sum_le_sum hh).trans
    rw [sum_const,nsmul_eq_mul,mul_pow]
    exact le_of_eq (by ring)
  have ne : U.Nonempty := ⟨fun _ => ⟨0,hL⟩,mem_univ _⟩
  obtain ⟨m,_,hm⟩ := U.exists_min_image (fun m => energy X (dot m) * L * M) ne
  have av := (sum_le_sum hm).trans total
  rw [sum_const,nsmul_eq_mul,show U.card = L^n by simp [U],Nat.cast_pow] at av
  have bound := le_of_mul_le_mul_left av (by positivity)
  refine ⟨m,?_⟩
  have target : (L:ℝ)*M ≤ ((X.image (dot m)).card:ℝ) * (325*3^n) := by
    apply le_of_mul_le_mul_left _ (pow_pos hX 2)
    calc
      _ ≤ ((X.image (dot m)).card:ℝ) * energy X (dot m) * (L*M) :=
        mul_le_mul_of_nonneg_right (support X _) (by positivity)
      _ = ((X.image (dot m)).card:ℝ) * (energy X (dot m) * L * M) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans_eq (by ring)
  exact_mod_cast target

end Reduction
