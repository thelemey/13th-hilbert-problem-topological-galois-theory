import Septic.CurveIndexSurfaceAffine
import Septic.HasseChangeBasis

/-! Записка 04. §7. Независимость коэффициентов обратной аффинной параметризации. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {D : IntermediateField k M} {B : Matrix I I M} {x : I → M}
variable {A : I × Option (Option I) → M} {q : M} {V : Matrix I I M}

omit [DecidableEq I] in
theorem matrix_product_mem (hb : ∀ i j, B i j ∈ D) (hv : ∀ i j, V i j ∈ D)
    (i j : I) : (B*V) i j ∈ D :=
  D.sum_mem (fun l _ => D.mul_mem (hb i l) (hv l j))

theorem inverse_data_mem (hi : AlgebraicIndependent k A) (hv : IsUnit V.det)
    (hV : ∀ i j, V i j ∈ D) (hq : q ∈ D)
    (hd : ∀ p, inverseData A V q p ∈ D) (p) : A p ∈ D := by
  have hb (i j) : backBlock A V i j ∈ D := hd (i,some (some j))
  have hs (i) : backShift A V q i ∈ D := hd (i,none)
  have he (i) : A (i,some none) ∈ D := hd (i,some none)
  have hr (i j) : rowBlock A i j ∈ D := by
    rw [← row_recover hi hv]
    exact matrix_product_mem (inverse_mem hb) (inverse_mem hV) i j
  obtain ⟨i,_|(_|j)⟩ := p
  · have hh := matrix_vector_mem (matrix_product_mem hr hV) hs i
    rw [forward_shift hi hv,Pi.neg_apply] at hh
    have hu := D.sub_mem (D.neg_mem hh) (D.mul_mem (he i) hq)
    rwa [neg_neg,shiftBlock,add_sub_cancel_right] at hu
  · exact he i
  exact hr i j

theorem inverse_data_independent (hi : AlgebraicIndependent k A) (hv : IsUnit V.det)
    (hV : ∀ i j, V i j ∈ (⊥ : IntermediateField k M)) (hq : q ∈ (⊥ : IntermediateField k M)) :
    AlgebraicIndependent k (inverseData A V q) := by
  let D := adjoin k (Set.range (inverseData A V q))
  exact HasseWitt.independent_generators hi (inverse_data_mem (D:=D) hi hv
    (fun i j => (show (⊥ : IntermediateField k M) ≤ D from bot_le) (hV i j)) ((show (⊥ : IntermediateField k M) ≤ D from bot_le) hq) (fun p => subset_adjoin _ _ (Set.mem_range_self p)))

end Septic.CurveIndex
