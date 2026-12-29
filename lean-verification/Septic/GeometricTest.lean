import Septic.ParameterJoin
import Septic.FiniteTraceTest

/-! Записка 51. Тест над алгебраическим замыканием выбранного поля внутри общего надполя. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField
variable {k K M Ω : Type} [Field k] [Field K] [Field M] [Field Ω]
    [Algebra K M] [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω]
    [Algebra k K] [Algebra k Ω] [IsScalarTower k K Ω]
    {X : Label → M}

def GeometricTest (k K Ω : Type) [Field k] [Field K] [Field Ω] [Algebra K M]
    [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω] [Algebra k K]
    [Algebra k Ω] [IsScalarTower k K Ω] (X : Label → M) : Prop :=
  let F := algebraicClosure K Ω
  let T := joined M F.val
  letI := joinedAlgebra M F.val
  ∀ i, FiniteTraceTest k K F (algebraMap M T ∘ X) i

theorem geometric_test (k Ω : Type) [Field k] [Field Ω] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [Algebra k K] [Algebra k Ω] [IsScalarTower k K Ω]
    [IsAlgClosed Ω] [CharZero Ω] [CharZero K]
    (hr : algebraicClosure K M = ⊥) (h : CurveField K M) (r : Moves K X)
    (hi : Function.Injective X) (hx : Hamilton X) (hp : ∏ i, X i = -1) :
    GeometricTest k K Ω X := by
  let F := algebraicClosure K Ω
  let T := joined M F.val
  letI : Algebra F T := joinedAlgebra M F.val
  letI : IsScalarTower K F T := joined_tower F.val
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  exact regular_trace_test k (joined_generate M F.val) hr h r hi hx hp

end Septic.Parameters
