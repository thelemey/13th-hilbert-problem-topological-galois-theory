import Septic.MotionsParameterBase

/-! Записка 61. §6. Исключение базиса поля констант из совместно независимого набора. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra F E]
    [Algebra k E] [IsScalarTower F k E] {ι J : Type} {v : ι → E} {u : J → k}

theorem independent_over_basis (hu : IsTranscendenceBasis F u)
    (hi : AlgebraicIndependent F (Sum.elim (algebraMap k E ∘ u) v)) :
    AlgebraicIndependent k v := by
  let D := adjoin F (Set.range u)
  let e := IsScalarTower.toAlgHom F k E
  let T := D.map e
  have hh : AlgebraicIndependent F (Sum.elim v (algebraMap k E ∘ u)) := by
    have he : Sum.elim v (algebraMap k E ∘ u) =
        Sum.elim (algebraMap k E ∘ u) v ∘ Equiv.sumComm ι J := by
      funext i;cases i <;> rfl
    rw [he]
    exact hi.comp _ (Equiv.sumComm _ _).injective
  have hv : AlgebraicIndependent T v := by
    unfold T D
    rw [adjoin_map,← Set.range_comp]
    exact algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hh).2
  let j : D →+* T := (e.toRingHom.comp D.val.toRingHom).codRestrict T.toSubring
    (fun c => ⟨c.val,c.property,rfl⟩)
  have he : AlgebraicIndependent D v :=
    AlgebraicIndependent.of_ringHom_of_comp_eq j (RingHom.id E) hv j.injective rfl
  letI : Algebra.IsAlgebraic D k := hu.isAlgebraic_field
  exact he.extendScalars k

end Septic.Motions
