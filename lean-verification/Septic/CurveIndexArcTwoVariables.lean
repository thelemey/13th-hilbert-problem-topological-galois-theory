import Septic.CurveIndexOrbitWeights
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 04. §2, лемма 3. Два независимых параметра в алгебраическом замыкании B(t). -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {k B K F : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra B K]
    [Algebra k K] [IsScalarTower k B K] [Algebra K F] [Algebra k F] [IsScalarTower k K F]

theorem pair_in_tower {u : B} {v : K} (hu : Transcendental k u) (hv : Transcendental B v) :
    AlgebraicIndependent k (twoCoeffs (algebraMap K F (algebraMap B K u)) (algebraMap K F v)) := by
  have ha : AlgebraicIndependent k (fun _ : Unit => u) :=
    algebraicIndependent_unique_type_iff.mpr hu
  have hb : AlgebraicIndependent B (fun _ : Unit => v) :=
    algebraicIndependent_unique_type_iff.mpr hv
  have hh : AlgebraicIndependent k (twoCoeffs (algebraMap B K u) v) :=
    switch_coeffs (ha.sumElim_comp hb)
  let i := IsScalarTower.toAlgHom k K F
  have he : twoCoeffs (algebraMap K F (algebraMap B K u)) (algebraMap K F v) =
      i ∘ twoCoeffs (algebraMap B K u) v := by
    funext j
    cases j <;> rfl
  rw [he]
  exact hh.map' (f:=i) i.injective

end Septic.CurveIndex
