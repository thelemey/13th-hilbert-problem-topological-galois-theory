import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 62. §9. Продолжение специализации до произвольного целого расширения над алгебраически замкнутым полем. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R S B k : Type} [CommRing R] [CommRing B] [Algebra R B] [Field k]

theorem integral_point [Algebra.IsIntegral R B] [IsAlgClosed k]
    (hi : Injective (algebraMap R B)) (g : R →+* k) (hg : Surjective g) :
    ∃ h : B →+* k, ∀ r, h (algebraMap R B r) = g r := by
  letI : (RingHom.ker g).IsMaximal := RingHom.ker_isMaximal_of_surjective g hg
  have he : RingHom.ker (algebraMap R B) ≤ RingHom.ker g := by
    intro a ha
    have hz : a = 0 := hi ((RingHom.mem_ker.mp ha).trans (map_zero _).symm)
    rw [hz]
    exact zero_mem _
  obtain ⟨Q,hQ,hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker g) he
  let P := Q.comap (algebraMap R B)
  haveI : P.IsMaximal := by rw [show P = _ from hP]; infer_instance
  letI : Field (R ⧸ P) := Ideal.Quotient.field P
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let u : (R ⧸ P) →+* k := Ideal.Quotient.lift P g (fun x hx =>
    RingHom.mem_ker.mp (show x ∈ RingHom.ker g by rw [← hP];exact hx))
  letI : Algebra (R ⧸ P) k := u.toAlgebra
  let j : (B ⧸ Q) →ₐ[R ⧸ P] k := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q),fun r => ?_⟩
  exact j.commutes (Ideal.Quotient.mk P r)

end Septic.QuarticMotion
