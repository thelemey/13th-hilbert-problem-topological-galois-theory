import Septic.HasseTwist

/-! Записка 55. §3. Явное отождествление четвёртой внешней степени со второй, скрученной знаком. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

noncomputable def reflexive (k E : Type) [Field k] [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] : E ≃ₗ[k] Dual k (Dual k E) :=
  Module.evalEquiv k E

variable [CharP k 17]

noncomputable def bidual (k : Type) [Field k] [CharP k 17] (four : Bool) :
    Exterior k four ≃ₗ[k] Dual k (Dual k (Exterior k four)) := by
  letI := finite_exterior k four
  exact reflexive k _

noncomputable def hodge (k : Type) [Field k] [CharP k 17] :
    Exterior k true ≃ₗ[k] Exterior k false :=
  (bidual k true).trans ((twist k).dualMap.trans (bidual k false).symm)

theorem hodge_apply (x : Exterior k true) (F : Dual k (Exterior k false)) :
    F (hodge k x) = twist k F x := by
  change bidual k false (hodge k x) F = _
  rw [hodge,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply]
  rfl

theorem hodge_action (x : Exterior k true) (g : Perm Label) :
    hodge k (act k true g x) = (g.sign : k) • act k false g (hodge k x) := by
  apply (bidual k false).injective
  apply LinearMap.ext
  intro F
  change F (hodge k _) = F (_ • _)
  rw [hodge_apply,map_smul]
  change ((act k true g).dualMap (twist k F)) x =
    (g.sign : k) • ((act k false g).dualMap F) (hodge k x)
  rw [twist_action,LinearMap.smul_apply,hodge_apply]


end Wedges

end Septic.HasseWitt
