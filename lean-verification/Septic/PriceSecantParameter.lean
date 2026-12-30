import Septic.PriceSecantEquation

/-! Записка 58. §8. Вторая точка сечения трансцендентна над полем первой точки и остальных коэффициентов. -/
namespace Septic.Price
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k U Ω I : Type} [Field k] [Field U] [Field Ω] [Algebra k U]
    [Algebra k Ω] [Algebra U Ω] [IsScalarTower k U Ω]
    [Fintype I] {t : I → Ω} {f : I → U} {q : I} {φ : U →ₐ[k] Ω}

noncomputable def omittedField (U : Type) [Field U] [Algebra U Ω] (t : I → Ω) (q : I) :=
  adjoin U (t '' {i | i ≠ q})

omit [Fintype I] in
theorem mem_omitted (U : Type) [Field U] [Algebra U Ω] {i : I} (hi : i ≠ q) :
    t i ∈ omittedField U t q := subset_adjoin _ _ ⟨i,hi,rfl⟩

theorem Secant.parameter (h : Secant t f φ)
    (ht : AlgebraicIndependent U t) (hu : Algebra.IsAlgebraic k⟮f q⟯ U)
    (hd : ∃ i, φ (f i) ≠ algebraMap U Ω (f i)) :
    Transcendental (omittedField U t q) (φ (f q)) := by
  let B := omittedField U t q
  letI : IsScalarTower k B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hn : Transcendental B (t q) := IntermediateField.transcendental_adjoin_iff.mpr
    (ht.transcendental_adjoin (s:={i | i ≠ q}) (show q ∉ {i | i ≠ q} from fun h => h rfl))
  intro ha
  let C := algebraicClosure B Ω
  have hb (x : Ω) (hx : x ∈ B) : x ∈ C := C.algebraMap_mem (⟨x,hx⟩ : B)
  have hc (i : I) : φ (f i) - algebraMap U Ω (f i) ∈ C :=
    C.sub_mem (mem_algebraicClosure_iff.mpr (algebraic_coordinates (B:=B) hu ha (f i)))
      (hb _ (B.algebraMap_mem _))
  apply hn
  rw [h.solve (h.separates ht hu hd)]
  apply mem_algebraicClosure_iff.mp
  apply C.div_mem _ (hc q)
  apply C.sub_mem C.zero_mem
  exact C.sum_mem fun i hi => C.mul_mem (hb _ (mem_omitted U (mem_erase.mp hi).1)) (hc i)

end Septic.Price
