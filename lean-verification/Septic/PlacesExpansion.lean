import Septic.RegularTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Записка 59. §5. Разложение по конечному набору алгебраических констант при произвольной степени расширения. -/
namespace Septic.Places
open IntermediateField Module Finset
open scoped Classical TensorProduct
variable {C k H Ω : Type} [Field C] [Field k] [Field H] [Field Ω] [Algebra C k]
    [Algebra C H] [Algebra C Ω] [Algebra H Ω] [IsScalarTower C H Ω]

theorem span_tensor [Algebra.IsAlgebraic C k] (i : k →ₐ[C] Ω)
    (ht : adjoin H (Set.range i) = ⊤) : Function.Surjective (tensorEval H i) := by
  letI : Algebra.IsAlgebraic C i.fieldRange := (AlgEquiv.ofInjectiveField i).isAlgebraic
  have he : (adjoin H (Set.range i)).toSubalgebra = Algebra.adjoin H (Set.range i) :=
    i.fieldRange.adjoin_toSubalgebra_of_isAlgebraic H (Or.inr inferInstance)
  have hl : Algebra.adjoin H (Set.range i) ≤ (tensorEval H i).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    refine ⟨1 ⊗ₜ[C] a,?_⟩
    change tensorEval H i (1 ⊗ₜ[C] a) = i a
    rw [tensorEval_tmul,map_one,one_mul]
  rw [← he,ht] at hl
  exact fun z => hl (show z ∈ (⊤ : IntermediateField H Ω).toSubalgebra from trivial)

theorem expansion [Algebra.IsAlgebraic C k] (i : k →ₐ[C] Ω)
    (ht : adjoin H (Set.range i) = ⊤) (x : Ω) :
    ∃ (D : IntermediateField C k) (_ : FiniteDimensional C D)
      (f : Fin (finrank C D) → H), x = ∑ j, f j • i (finBasis C D j).val := by
  obtain ⟨t,rfl⟩ := span_tensor i ht x
  obtain ⟨D,hd,u,rfl⟩ := finite_tensor_support t
  let b := (finBasis C D).baseChange H
  refine ⟨D,hd,b.repr u,?_⟩
  change tensorEval H i (tensorInclusion H D u) = _
  conv_lhs => rw [← b.sum_repr u]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,map_smul]
  change (b.repr u j) • tensorEval H i (tensorInclusion H D ((finBasis C D).baseChange H j)) = _
  rw [Basis.baseChange_apply]
  change (b.repr u j) • tensorEval H i ((1:H) ⊗ₜ[C] (finBasis C D j).val) = _
  rw [tensorEval_tmul,map_one,one_mul]

theorem independent_after [CharZero C] [Algebra.IsAlgebraic C k]
    (i : k →ₐ[C] Ω) (hc : algebraicClosure C H = ⊥)
    (D : IntermediateField C k) [FiniteDimensional C D] :
    LinearIndependent H (fun j => i (finBasis C D j).val) := by
  let g := tensorEval H (i.comp D.val)
  have hi := regular_tensor_injective hc (i.comp D.val)
  have hh := ((finBasis C D).baseChange H).linearIndependent.map' g.toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  have he : g.toLinearMap ∘ ((finBasis C D).baseChange H) = fun j => i (finBasis C D j).val := by
    funext j
    rw [Function.comp_apply,Basis.baseChange_apply]
    change tensorEval H (i.comp D.val) ((1:H) ⊗ₜ[C] (finBasis C D j)) = i (finBasis C D j).val
    rw [tensorEval_tmul,map_one,one_mul]
    rfl
  rwa [he] at hh

end Septic.Places
