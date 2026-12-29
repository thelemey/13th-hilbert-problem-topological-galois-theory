import Septic.HasseNaturalDuality

/-! Записка 55. §3. Целочисленность знакового изоморфизма и действие группы на локальных решётках. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges
open Pic Ninety IntermediateField Polynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))

variable {r s : Bool}

theorem integral_of_constant_matrix
    (f : Exterior M r →ₗ[M] Exterior M s) (g : Exterior k r →ₗ[k] Exterior k s)
    (he : ∀ u, f (extendScalars (algebraMap k M) r u) =
      extendScalars (algebraMap k M) s (g u))
    {y : Exterior M r} (hy : IntegralAt w.val y) : IntegralAt w.val (f y) := by
  rw [standard_lattice] at hy ⊢
  intro I
  let F := (coefficient (labels M) I).comp f
  change w.val (F y) ≤ 1
  rw [evaluation_sum y F]
  apply w.val.map_sum_le
  intro J _
  apply val_mul_bound (hy J)
  change w.val (coefficient (labels M) I (f (powerWedge (labels M) J))) ≤ 1
  rw [← extend_power (algebraMap k M),he,standard_extension]
  exact w.property.2 _

theorem hodge_integral (y : Exterior M true) (w : Place k M) :
    IntegralAt w.val (hodge M y) ↔ IntegralAt w.val y := by
  constructor
  · intro hy
    have hh := integral_of_constant_matrix (hodge M).symm.toLinearMap (hodge k).symm.toLinearMap
      (fun u => show (hodge M).symm _ = _ from (hodge M).symm_apply_eq.mpr (by
        rw [hodge_natural,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply])) hy
    rwa [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at hh
  exact integral_of_constant_matrix (hodge M).toLinearMap (hodge k).toLinearMap
    (hodge_natural (algebraMap k M))

omit [CharP k 17] in
theorem act_integral (g : Perm Label) (hx : IntegralAt w.val x) :
    IntegralAt w.val (act M four g x) := by
  intro F hF
  change w.val ((F.comp (act M four g)) x) ≤ 1
  apply hx
  intro y hy
  rw [LinearMap.comp_apply,act_wedge]
  exact hF _ (fun a i => hy a (g.symm i))

theorem action_integral (g : Perm Label) (hx : IntegralAt ((σ g).symm • w).val x) :
    IntegralAt w.val (action σ four g x) := by
  apply act_integral
  rw [standard_lattice] at hx ⊢
  intro I
  rw [standard_extension]
  exact hx I

omit [CharP k 17] in
theorem hodge_action_full (g : Perm Label) (y : Exterior M true) :
    hodge M (action σ true g y) = (g.sign : M) • action σ false g (hodge M y) := by
  rw [action,action,diagonal,diagonal,LinearMap.comp_apply,LinearMap.comp_apply,
    hodge_action,hodge_natural]


end Wedges

end Septic.HasseWitt
