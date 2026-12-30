import Septic.PriceScalarSplit
import Septic.PriceEquivariant

/-! Записка 58. §4. Единое поле значений для всех меток. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}

variable {G P A : Type} [Group G] [Field P] [Field A] [Algebra A P] [Algebra A E]
    [Algebra A M] [IsScalarTower A E M] {π : (M ≃ₐ[E] M) → G}
    {f : P →ₐ[A] (G → M)} {d : ℕ}

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem field_of_values (hf : RegularModel E f d) (ha : ∀ a, Aligned π (f a)) :
    ∃ L : IntermediateField k M, algebraicClosure k M ≤ L ∧ Algebra.trdeg k L ≤ d ∧
      Distinguishes (modelOver L π).val := by
  obtain ⟨B,hb,R,_,_,_,_,s,t,_,ht⟩ := hf
  let L := (algebraicClosure B M).restrictScalars k
  refine ⟨L,algebraicClosure.le_restrictScalars k B M,?_,?_⟩
  · change Algebra.trdeg k (algebraicClosure B M) ≤ _
    rw [trdeg_algebraic k B (algebraicClosure B M)]
    exact hb
  intro i j hij
  obtain ⟨b,hb'⟩ := split_separates s i j hij
  let w := s ((1:M) ⊗ₜ[B] b)
  have he : evaluate E f (t ((1:E) ⊗ₜ[B] b)) = w := by
    funext g
    rw [ht,map_one,one_mul]
  have hw : w ∈ modelOver L π := by
    apply mem_modelOver.mpr
    refine ⟨fun g => mem_algebraicClosure_iff.mpr (component_value s b g),?_⟩
    rw [← he]
    exact tensor_aligned ha _
  exact ⟨⟨w,hw⟩,hb'⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem small_over_constants {C L : IntermediateField k M} (h : C ≤ L)
    (ht : Algebra.trdeg k L ≤ d) : Algebra.trdeg C (extendScalars h) ≤ d := by
  letI : Algebra C L := (inclusion h).toAlgebra
  letI : IsScalarTower k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Algebra.trdeg C L ≤ _
  apply le_trans _ ht
  rw [← trdeg_add_eq k C (A:=L)]
  exact le_add_self

end Scalar

end Septic.Price
