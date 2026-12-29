import Septic.HasseCechFormula
import Septic.HasseCechBoundaries

/-! Записка 55. §5. Полулинейный оператор на H¹ Чеха, индуцированный Фробениусом на поле кривой. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech
open LaurentPolynomial
variable {four : Bool}

variable [CharP k 17]
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def onModes (k : Type) [Field k] [CharP k 17] (four : Bool) :
    (Mode four → k) →ₛₗ[frobenius k 17] (Mode four → k) where
  toFun x := (HW k four).mulVec (fun i => (x i)^17)
  map_add' x y := by
    have hh : (fun i => ((x+y) i)^17) = (fun i => x i ^17) + (fun i => y i ^17) := by
      funext i
      simp only [Pi.add_apply,add_pow_char _ _ 17]
    rw [hh,Matrix.mulVec_add]
  map_smul' c x := by
    have hh : (fun i => ((c • x) i)^17) = frobenius k 17 c • (fun i => x i ^17) := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,frobenius_def,mul_pow]
    rw [hh,Matrix.mulVec_smul]

noncomputable def inducedFrob (k : Type) [Field k] [CharP k 17] (four : Bool) :
    H1 k four →ₛₗ[frobenius k 17] H1 k four :=
  (modes k four).symm.toLinearMap.comp ((onModes k four).comp (modes k four).toLinearMap)

noncomputable def cls (p : Chains k four) : H1 k four :=
  (LinearMap.ker (read k four)).mkQ p

omit [CharP k 17] in
theorem class_coordinates (p : Chains k four) : modes k four (cls p) = read k four p := rfl

theorem induced_class (p : Chains k four) :
    inducedFrob k four (cls p) = cls (rise p) := by
  apply (modes k four).injective
  change modes k four ((modes k four).symm (onModes k four _)) = _
  rw [LinearEquiv.apply_symm_apply,class_coordinates]
  exact (read_rise p).symm

theorem mode_bijective [IsAlgClosed k] : Function.Bijective (onModes k four) := by
  have he : Function.Bijective (fun x : Mode four → k => fun i => (x i)^17) := by
    constructor
    · intro x y h
      funext i
      exact (frobenius k 17).injective (congrFun h i)
    intro y
    choose x hx using fun i => (surjective_frobenius k 17) (y i)
    exact ⟨x,funext hx⟩
  have hg : Function.Bijective (HW k four).mulVec :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr (invertible k four),
     Matrix.mulVec_surjective_iff_isUnit.mpr (invertible k four)⟩
  exact hg.comp he

theorem induced_bijective [IsAlgClosed k] : Function.Bijective (inducedFrob k four) :=
  (modes k four).symm.bijective.comp (mode_bijective.comp (modes k four).bijective)


end Cech

end Septic.HasseWitt
