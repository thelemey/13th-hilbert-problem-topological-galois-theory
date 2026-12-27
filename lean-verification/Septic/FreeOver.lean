import Septic.RangeBasis
import Septic.MovingMinors

/-! Записка 47. Применение теоремы о свободных правых координатах
к надполю данного трёхмерного поля. -/
namespace Septic
open IntermediateField
variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k F] [Algebra k M] [Algebra F M]
    [IsScalarTower k F M] {a b c u : F} {x : Label → F} {T : Label → M}
open Diagram Diagram.Sample

theorem free_over [CharZero k] [CharZero M] [IsAlgClosed M]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k F = 3) (ht : IsTranscendenceBasis F T) (hu : Transcendental k u) :
    let j := algebraMap F M
    IsTranscendenceBasis k (Sum.elim T ![j a,j b,j c]) ∧
    ∃ d : Fin 3 → Derivation k M M, ∃ U W z, Directions d (j a) (j b) (j c) T ∧
      RegularPencil (j ∘ x) T U W z ∧ NonzeroJacobians d U W z ∧ OnPlane d (j u) U W z := by
  intro j
  obtain ⟨E,hE,hm,hb⟩ := range_basis k ht
  have hh : AlgebraicIndependent k ![j a,j b,j c] := by
    have hj : ![j a,j b,j c] = j ∘ ![a,b,c] := by funext i; fin_cases i <;> rfl
    rw [hj]
    exact ((IsScalarTower.toAlgHom k F M).algebraicIndependent_iff j.injective).mpr hi
  have hn : Transcendental k (j u) := by
    exact fun ha => hu ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k F M) j.injective).mp ha)
  exact free_planes hh (hx.map j) E (hE.trans he) (hm a) (hm b) (hm c)
    (fun i => hm (x i)) hb (hm u) hn

end Septic
