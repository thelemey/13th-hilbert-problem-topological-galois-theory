import Septic.CycleDescent
import Septic.ActionMove

/-! Записка 49, §7. Действие целочисленного цикла вложений на классах и совместимость с группой точек. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist
variable [CharZero C] [CharZero N] [IsAlgClosed F]

noncomputable def correspondence (hC : CurveField F C) (hN : CurveField F N) :
    Cycles F C N →+ (Pic0 F N →+ Pic0 F C) :=
  FreeAbelianGroup.lift fun j => (transfer hC hN j).push

variable (hC : CurveField F C) (hN : CurveField F N)

theorem correspond_restrict [CharZero B] (hB : CurveField F B)
    {j : B →ₐ[F] C} (c : Transfer j) (z : Cycles F C N) :
    c.push.comp (correspondence hC hN z) =
      correspondence hB hN (restrictCycles j z) := by
  let f : (Pic0 F N →+ Pic0 F C) →+ (Pic0 F N →+ Pic0 F B) :=
    AddMonoidHom.compHom c.push
  have he : f.comp (correspondence hC hN) =
      (correspondence hB hN).comp (restrictCycles j) := by
    apply FreeAbelianGroup.lift_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,restrictCycles,FreeAbelianGroup.map_of_apply,
      correspondence,FreeAbelianGroup.lift_apply_of]
    exact c.push_comp hN (transfer hC hN σ) (transfer hB hN (σ.comp j))
  exact DFunLike.congr_fun he z

theorem correspond_point {W : WeierstrassCurve F} {P : Points W C}
    {f : Pic0 F C →+ W.toAffine.Point} (hf : Represents P f) (z : Cycles F C N) :
    Represents (sample P z) (f.comp (correspondence hC hN z)) := by
  let g : (Pic0 F N →+ Pic0 F C) →+ (Pic0 F N →+ W.toAffine.Point) :=
    AddMonoidHom.compHom f
  change Represents (sample P z) (g (correspondence hC hN z))
  refine FreeAbelianGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_zero,map_zero,map_zero]
    exact Represents.zero
  · intro σ
    rw [sample,FreeAbelianGroup.lift_apply_of,correspondence,FreeAbelianGroup.lift_apply_of]
    exact hf.comp hN (transfer hC hN σ)
  · intro σ ih
    rw [map_neg,map_neg,map_neg]
    exact ih.neg
  intro u v hu hv
  rw [map_add,map_add,map_add]
  exact hu.add hN hv

end Septic.Pic
