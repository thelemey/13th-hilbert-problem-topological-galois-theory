import Septic.WildIrreducible

/-! Записка 56. §4. Поле выбранной ветви над уже вложенным вспомогательным полем. -/
namespace Septic.Wild
open IntermediateField
open scoped IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] {j : M →+* Ω} {y : Ω}

theorem adjoin_in_ambient (C : Type) [Field C] [Algebra C M] {q : M}
    (hy : y^17-y = j q) :
    ∃ (N : Type) (_ : Field N) (_ : Algebra M N) (_ : Algebra C N) (_ : IsScalarTower C M N)
      (i : N →+* Ω) (w : N), i w = y ∧
      (∀ a, i (algebraMap M N a) = j a) ∧ w^17-w = algebraMap M N q ∧ M⟮w⟯ = ⊤ := by
  letI : Algebra M Ω := j.toAlgebra
  let N := M⟮y⟯
  letI : Algebra C N := ((algebraMap M N).comp (algebraMap C M)).toAlgebra
  letI : IsScalarTower C M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w : N := ⟨y,mem_adjoin_simple_self M y⟩
  let i := N.val.toRingHom
  refine ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,i,w,rfl,
    fun _ => rfl,?_,generate M y⟩
  apply i.injective
  rw [map_sub,map_pow]
  exact hy

end Septic.Wild
