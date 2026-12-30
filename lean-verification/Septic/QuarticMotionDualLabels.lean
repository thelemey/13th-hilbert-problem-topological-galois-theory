import Septic.QuarticMotionDualLift

/-! Записка 62. §6. Действие перестановок на факторе по константам и контрагредиентное действие. -/
namespace Septic.QuarticMotion
open Finset Equiv Module
open scoped Classical
variable {k I : Type} [Field k] [Fintype I]

def relabel (k : Type) [Field k] (p : Perm I) : Module.End k (I → k) where
  toFun x := x ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def onClasses (k : Type) [Field k] (p : Perm I) :
    Module.End k (ModConstants k I) :=
  (constantLine k I).mapQ (constantLine k I) (relabel k p) (by
    apply Submodule.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Submodule.subset_span (Set.mem_singleton (fun _ : I => (1 : k))))

omit [Fintype I] in
theorem move_axis (p : Perm I) (i : I) :
    onClasses k p⁻¹ (axisClass k i) = axisClass k (p i) := by
  change (constantLine k I).mkQ ((Pi.single i (1 : k) : I → k) ∘ (p⁻¹ : Perm I)) =
    (constantLine k I).mkQ _
  apply congrArg
  funext j
  have he : p⁻¹ j = i ↔ j = p i := p.symm_apply_eq
  simp only [Function.comp_apply,Pi.single_apply,he]

noncomputable def onCovectors (k : Type) [Field k] (p : Perm I) :
    Module.End k (Dual k (ModConstants k I)) :=
  Module.Dual.transpose (onClasses k p⁻¹)

theorem relabel_dual (p : Perm I) (f : Dual k (ModConstants k I)) :
    (dualHyperplane k I (onCovectors k p f)).val = (dualHyperplane k I f).val ∘ p := by
  funext i
  exact congrArg f (move_axis p i)

end Septic.QuarticMotion
