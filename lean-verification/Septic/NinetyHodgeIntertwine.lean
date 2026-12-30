import Septic.NinetyHodgeExterior
import Septic.NinetyHodgePullback

/-! Записка 52. §4. Эквивариантность отождествления с внешней степенью и перенос звезды. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

open Equiv

def permute (k : Type) [Field k] (p : Perm Label) : Module.End k (standard k) where
  toFun x := ⟨x.val ∘ p,(Equiv.sum_comp p x.val).trans (show ∑ i, x.val i = 0 from x.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem intertwines (p : Perm Label) :
    (components k).comp (exteriorPower.map 3 (permute k p)) =
      (pull p).comp (components k) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  funext a b c
  change components k (exteriorPower.map 3 (permute k p) (ιMulti k 3 v)) a b c =
    components k (ιMulti k 3 v) (p a) (p b) (p c)
  rw [map_apply_ιMulti,components_pure,components_pure]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases j <;> rfl

variable [CharZero k] {u : k}

theorem exterior_action (p : Perm Label) (w : Exterior k) :
    (exteriorEquiv k (exteriorPower.map 3 (permute k p) w)).val =
      pull p (exteriorEquiv k w).val :=
  LinearMap.congr_fun (intertwines p) w

noncomputable def hodge (hu : u^2 = -7) (r : k) : Module.End k (Exterior k) :=
  (exteriorEquiv k).symm.toLinearMap.comp ((normalized hu r).comp (exteriorEquiv k).toLinearMap)

theorem hodge_apply (hu : u^2 = -7) (r : k) (v : Exterior k) :
    exteriorEquiv k (hodge hu r v) = normalized hu r (exteriorEquiv k v) :=
  (exteriorEquiv k).apply_symm_apply _

omit [CharZero k] in
theorem equiv_neg {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (e : V ≃ₗ[k] W) (x : V) : e (-x) = -e x := map_neg e x

theorem hodge_sq (hu : u^2 = -7) {r : k} (hr : r^2 = 7) :
    hodge hu r ^ 2 = -1 := by
  apply LinearMap.ext
  intro w
  apply (exteriorEquiv k).injective
  rw [sq,Module.End.mul_apply,hodge_apply,hodge_apply,← Module.End.mul_apply,← sq,
    square hu hr,LinearMap.neg_apply,Module.End.one_apply,LinearMap.neg_apply,
    Module.End.one_apply,equiv_neg]

theorem hodge_commutes (hu : u^2 = -7) (r : k) (p : A7) :
    Commute (hodge hu r) (exteriorPower.map 3 (permute k p.val)) := by
  apply LinearMap.ext
  intro w
  apply (exteriorEquiv k).injective
  rw [Module.End.mul_apply,Module.End.mul_apply,hodge_apply]
  apply Subtype.ext
  rw [exterior_action,hodge_apply]
  have he : exteriorEquiv k (exteriorPower.map 3 (permute k p.val) w) =
      ⟨_,pull_cube p.val (exteriorEquiv k w).property⟩ :=
    Subtype.ext (exterior_action p.val w)
  rw [he]
  exact commutes hu r p _

end Hodge

end Septic.Ninety
