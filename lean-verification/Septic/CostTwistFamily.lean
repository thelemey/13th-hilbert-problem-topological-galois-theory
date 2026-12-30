import Septic.CostTwistGrid

/-! Записка 60. §4. Семейство плоскостей над полем коэффициентов с фиксированной специализацией. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {V : ValuationSubring M}

noncomputable def constantTerm (x : Fin n → M) := (pointsPolynomial univ x).coeff 0

open Polynomial in
theorem constant_term_prod (x : Fin n → M) : constantTerm x = ∏ i, -x i := by
  simp [constantTerm,coeff_zero_eq_eval_zero,pointsPolynomial,eval_prod]

theorem constant_term_ne (hi : AlgebraicIndependent k x) : constantTerm x ≠ 0 := by
  rw [constant_term_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  apply neg_ne_zero.mpr
  intro hz
  exact hi.transcendental i (by rw [hz];exact isAlgebraic_zero)

theorem reduce_product {y : Fin n → Resid V} (hx : ∀ i, Reduces V (x i) (y i)) :
    Reduces V (constantTerm x) (constantTerm y) := by
  choose a ha hb using hx
  rw [constant_term_prod,constant_term_prod]
  exact ⟨∏ i, -a i,by simp only [map_prod,map_neg,ha],by simp only [map_prod,map_neg,hb]⟩

omit [Algebra k M] in
theorem constant_term_zero {j : k →+* Resid V}
    (hx : ∀ i, Reduces V (x i) (j (grid k e i))) (hr : 0 < r) :
    Reduces V (constantTerm x) 0 := by
  have he := reduce_product (y:=j ∘ grid k e) hx
  have hh : constantTerm (j ∘ grid k e) = 0 := by
    rw [constant_term_prod]
    exact prod_eq_zero (mem_univ (e (.inr ⟨0,hr⟩))) (by simp [grid_right])
  rwa [hh] at he

noncomputable def planeFamily (x : Fin n → M) (h : m+1 ≤ n) (b : Fin n × Fin (m+1) → k)
    (u : Fin n × Fin (m+1)) :=
  algebraMap k M (gridBasis k h u) + constantTerm x * algebraMap k M (b u)

theorem family_defined (x : Fin n → M) (h : m+1 ≤ n) (b : Fin n × Fin (m+1) → k)
    (u) : planeFamily x h b u ∈ unorderedField k x := by
  let F := unorderedField k x
  exact F.add_mem (F.algebraMap_mem _) (F.mul_mem
    (show constantTerm x ∈ F from subset_adjoin k _ (Set.mem_range_self 0)) (F.algebraMap_mem _))

theorem family_reduce {j : k →+* Resid V}
    (hc : ∀ c, Reduces V (algebraMap k M c) (j c)) (hx : ∀ i, Reduces V (x i) (j (grid k e i)))
    (hr : 0 < r) (h : m+1 ≤ n) (b : Fin n × Fin (m+1) → k) (u) :
    Reduces V (planeFamily x h b u) (j (gridBasis k h u)) := by
  simpa only [zero_mul,add_zero] using
    (hc (gridBasis k h u)).add ((constant_term_zero hx hr).mul (hc (b u)))

end Septic.Cost
