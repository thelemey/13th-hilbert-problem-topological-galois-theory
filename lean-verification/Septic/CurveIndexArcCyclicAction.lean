import Septic.CurveIndexArcTwoVariables
import Septic.CurveIndexArcCyclicNorm

/-! Записка 04. §2, лемма 3. Построение поля коэффициентов и автоморфизма для двух трёхциклов. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial
open scoped Classical
variable {k B K F : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra B K]
    [Algebra k K] [IsScalarTower k B K] [Algebra K F] [Algebra k F] [IsScalarTower k K F]

theorem cyclic_pair (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (u v : F) (β : F ≃ₐ[k] F)
      (a : Fin 3 → F) (b : F), AlgebraicIndependent k (twoCoeffs u v) ∧
      β u = u ∧ β v = v ∧ ResidualTriple v a ∧ (∀ i, β (a i) = a (tailCycle i)) ∧
      b^7 = -(v * ∏ i, a i) ∧ b ≠ 0 ∧ β b = b := by
  let B := RatFunc k
  let K := RatFunc B
  let F := AlgebraicClosure K
  letI : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let u := algebraMap K F (algebraMap B K RatFunc.X)
  let v := algebraMap K F (algebraMap B[X] K X)
  have hi : AlgebraicIndependent k (twoCoeffs u v) := by
    unfold u v K
    rw [RatFunc.algebraMap_X]
    exact pair_in_tower RatFunc.transcendental_X RatFunc.transcendental_X
  obtain ⟨σ,a,ha,hc⟩ := residual_cycle (K:=K) B F
  let β := σ.restrictScalars k
  have hu : β u = u := σ.commutes _
  have hv : β v = v := σ.commutes _
  have hn : v ≠ 0 := by
    intro h
    exact hi.transcendental (.inr ()) (show IsAlgebraic k v from h.symm ▸ isAlgebraic_zero)
  obtain ⟨b,hb,hb',hf⟩ := cyclic_norm ha (β:=β) hc hv hn
  exact ⟨F,inferInstance,inferInstance,u,v,β^7,a,b,hi,power_seven_fixed hu,power_seven_fixed hv,
    ha,seventh_cycle (β:=β) hc,hb,hb',hf⟩

end Septic.CurveIndex
