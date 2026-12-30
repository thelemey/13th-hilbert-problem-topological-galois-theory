import Septic.QuarticMotionConstantQuotient

/-! Записка 62. §6. Линейные формы на факторе по константам и гиперплоскость суммы нуль. -/
namespace Septic.QuarticMotion
open Finset Equiv Module
open scoped Classical
variable {k I : Type} [Field k] [Fintype I]

theorem dual_evaluation (f : Dual k (ModConstants k I)) (x : I → k) :
    f ((constantLine k I).mkQ x) = ∑ i, x i * (dualCoordinates k I f).val i := by
  rw [class_expansion,map_sum]
  exact sum_congr rfl fun i _ => map_smul f _ _

noncomputable def formOfSumZero (u : zeroTotal k I) : Dual k (ModConstants k I) :=
  let f : (I → k) →ₗ[k] k :=
    { toFun := fun x => ∑ i, x i * u.val i
      map_add' := fun x y => by simp [add_mul,sum_add_distrib]
      map_smul' := fun a x => by simp [mul_assoc,mul_sum] }
  (constantLine k I).liftQ f (by
    apply Submodule.span_le.mpr
    rintro x (rfl : x = fun _ => 1)
    change ∑ i, (1 : k) * u.val i = 0
    simp only [one_mul]
    exact u.property)

theorem formOfSumZero_axis (u : zeroTotal k I) (i : I) :
    formOfSumZero u (axisClass k i) = u.val i := by
  change ∑ j, (Pi.single i (1 : k) : I → k) j * u.val j = u.val i
  simp [Pi.single_apply,ite_mul]

noncomputable def dualHyperplane (k I : Type) [Field k] [Fintype I] :
    Dual k (ModConstants k I) ≃ₗ[k] zeroTotal k I :=
  { dualCoordinates k I with
    invFun := formOfSumZero
    left_inv := by
      intro f
      apply LinearMap.ext
      intro q
      obtain ⟨x,rfl⟩ := (constantLine k I).mkQ_surjective q
      exact (dual_evaluation f x).symm
    right_inv := fun u => Subtype.ext (funext (formOfSumZero_axis u)) }

end Septic.QuarticMotion
