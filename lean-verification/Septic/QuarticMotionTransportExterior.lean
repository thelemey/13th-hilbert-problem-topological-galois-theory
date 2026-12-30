import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Записка 62. §6. Перенос сплетающего изоморфизма на третью внешнюю степень. -/
namespace Septic.QuarticMotion
open Finset Equiv Module
open scoped Classical
variable {k : Type} [Field k]

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

noncomputable def transportThird (e : V ≃ₗ[k] W) :
    (⋀[k]^3 V) ≃ₗ[k] (⋀[k]^3 W) :=
  { exteriorPower.map 3 e.toLinearMap with
    invFun := exteriorPower.map 3 e.symm.toLinearMap
    left_inv := fun v => by
      change exteriorPower.map 3 e.symm.toLinearMap (exteriorPower.map 3 e.toLinearMap v) = v
      rw [← LinearMap.comp_apply,← exteriorPower.map_comp,
        LinearEquiv.symm_comp,exteriorPower.map_id,LinearMap.id_apply]
    right_inv := fun w => by
      change exteriorPower.map 3 e.toLinearMap (exteriorPower.map 3 e.symm.toLinearMap w) = w
      rw [← LinearMap.comp_apply,← exteriorPower.map_comp,
        LinearEquiv.comp_symm,exteriorPower.map_id,LinearMap.id_apply] }

theorem transport_intertwines (e : V ≃ₗ[k] W) (f : Module.End k V) (g : Module.End k W)
    (h : ∀ x, e (f x) = g (e x)) (x : ⋀[k]^3 V) :
    transportThird e (exteriorPower.map 3 f x) = exteriorPower.map 3 g (transportThird e x) := by
  have he : e.toLinearMap.comp f = g.comp e.toLinearMap := LinearMap.ext h
  change exteriorPower.map 3 e.toLinearMap (exteriorPower.map 3 f x) =
    exteriorPower.map 3 g (exteriorPower.map 3 e.toLinearMap x)
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp,he,exteriorPower.map_comp,
    LinearMap.comp_apply]

end Septic.QuarticMotion
