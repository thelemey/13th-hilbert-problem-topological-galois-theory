import Septic.TensorCoefficients
import Septic.FiniteEvaluation
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! Записка 44, §9. Произведение двух целых аффинных схем над
алгебраически замкнутым полем цело в случае, когда один множитель
является спектром поля. Ограничения на размер расширения нет. -/
namespace Septic
open Module
open scoped TensorProduct
variable {k E A : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    [CommRing A] [Algebra k A] [IsDomain A]

theorem finite_tensor_product_ne [Algebra.FiniteType k A]
    {s t : A ⊗[k] E} (hs : s ≠ 0) (ht : t ≠ 0) : s*t ≠ 0 := by
  classical
  let b := Free.chooseBasis k E
  obtain ⟨i,hi⟩ := tensor_nonzero_coefficient b hs
  obtain ⟨j,hj⟩ := tensor_nonzero_coefficient b ht
  obtain ⟨f,hf⟩ := finite_evaluation_ne (k := k) (mul_ne_zero hi hj)
  let g := Algebra.TensorProduct.map f (AlgHom.id k E)
  have he {r : A ⊗[k] E} (m) (h : f (TensorProduct.equivFinsuppOfBasisRight b r m) ≠ 0) :
      g r ≠ 0 := by
    intro hz
    rw [← tensor_coefficient b f r m] at h
    exact h (by rw [show Algebra.TensorProduct.map f (AlgHom.id k E) r = 0 from hz,map_zero];rfl)
  let l := Algebra.TensorProduct.lid k E
  have hn {r : k ⊗[k] E} (h : r ≠ 0) : l r ≠ 0 := (map_ne_zero_iff l l.injective).mpr h
  rw [map_mul] at hf
  intro hz
  have hh := congrArg (fun u => l (g u)) hz
  simp only [map_mul,map_zero] at hh
  exact mul_ne_zero (hn (he i (left_ne_zero_of_mul hf))) (hn (he j (right_ne_zero_of_mul hf))) hh

theorem integral_product_ne {s t : A ⊗[k] E} (hs : s ≠ 0) (ht : t ≠ 0) : s*t ≠ 0 := by
  classical
  obtain ⟨U,hU⟩ := TensorProduct.exists_finset s
  obtain ⟨W,hW⟩ := TensorProduct.exists_finset t
  let S := (U ∪ W).image Prod.fst
  let B := Algebra.adjoin k (S : Set A)
  letI : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  let j := Algebra.TensorProduct.map B.val (AlgHom.id k E)
  have hj : Function.Injective j := tensor_left_injective B.val Subtype.val_injective
  have he (V : Finset (A × E)) (h : V ⊆ U ∪ W) :
      ∃ r : B ⊗[k] E, j r = ∑ i ∈ V, i.1 ⊗ₜ[k] i.2 := by
    have hm (i : V) : i.val.1 ∈ B := Algebra.subset_adjoin
      (Finset.mem_image_of_mem Prod.fst (h i.property))
    refine ⟨∑ i : V, (⟨i.val.1,hm i⟩ : B) ⊗ₜ[k] i.val.2,?_⟩
    rw [map_sum]
    exact Finset.sum_attach V (fun i => i.1 ⊗ₜ[k] i.2)
  obtain ⟨a,ha⟩ := he U Finset.subset_union_left
  obtain ⟨b,hb⟩ := he W Finset.subset_union_right
  rw [hU,← ha] at hs ⊢
  rw [hW,← hb] at ht ⊢
  rw [← map_mul,map_ne_zero_iff j hj]
  exact finite_tensor_product_ne ((map_ne_zero_iff j hj).mp hs) ((map_ne_zero_iff j hj).mp ht)

theorem integral_product (k A E : Type) [Field k] [IsAlgClosed k] [Field A] [Field E]
    [Algebra k A] [Algebra k E] : IsDomain (A ⊗[k] E) := by
  letI : NoZeroDivisors (A ⊗[k] E) :=
    ⟨fun h => or_iff_not_imp_left.mpr fun ha => by_contra fun hb =>
      integral_product_ne ha hb h⟩
  exact NoZeroDivisors.to_isDomain _

end Septic
