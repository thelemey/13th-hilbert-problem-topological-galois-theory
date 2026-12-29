import Septic.HasseCechChartIso
import Septic.HasseCechFieldMaps

/-! Записка 55. §3. Знаковое скручивание на обеих картах и на когомологиях. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))
open scoped Charts
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

noncomputable def dualMap (k : Type) [Field k] (M : Type) [Field M] [CharP M 17]
    [Algebra k M] : Exterior M true ≃ₗ[k] Exterior M false :=
  (hodge M).restrictScalars k

theorem dual_preserves (P : ℤᵐ⁰ → Prop) (y : Exterior M true) :
    dualMap k M y ∈ tensorSpace k t false P ↔ y ∈ tensorSpace k t true P := by
  rw [tensor_iff,tensor_iff]
  exact forall_congr' fun w => imp_congr_right (fun _ => hodge_integral y w)

theorem dual_respects (k : Type) [Field k] [CharP k 17] [Algebra k M] (t : M) :
    (vectors k t true).Respects (vectors k t false) (dualMap k M).toLinearMap :=
  ⟨fun y => (dual_preserves (· ≤ 1) y).mpr,fun y => (dual_preserves (1 ≤ ·) y).mpr,
    fun y => (dual_preserves (· = 1) y).mpr⟩

theorem dual_symm_respects (k : Type) [Field k] [CharP k 17] [Algebra k M] (t : M) :
    (vectors k t false).Respects (vectors k t true) (dualMap k M).symm.toLinearMap := by
  have he (P : ℤᵐ⁰ → Prop) (y : Exterior M false) (hy : y ∈ tensorSpace k t false P) :
      (dualMap k M).symm y ∈ tensorSpace k t true P := by
    rw [← dual_preserves,LinearEquiv.apply_symm_apply]
    exact hy
  exact ⟨he (· ≤ 1),he (1 ≤ ·),he (· = 1)⟩

noncomputable def dualCoh (k : Type) [Field k] [CharP k 17] [Algebra k M] (t : M) :
    (vectors k t true).Coh ≃ₗ[k] (vectors k t false).Coh :=
  Charts.quotientIso (dualMap k M) (dual_respects k t) (dual_symm_respects k t)

theorem dual_phi (y : (vectors k t true).Coh) :
    dualCoh k t ((phi_respects k t true).coh y) = (phi_respects k t false).coh (dualCoh k t y) :=
  Charts.quotient_commutes (dualMap k M) (dual_respects k t) (dual_symm_respects k t)
    (phi_respects k t true) (phi_respects k t false) (fun u => hodge_phi u) y

theorem dual_action (g : Perm Label) (y : (vectors k t true).Coh) :
    dualCoh k t ((group_respects σ true g).coh y) =
      (g.sign : k) • (group_respects σ false g).coh (dualCoh k t y) := by
  apply Charts.quotient_twists (dualMap k M) (dual_respects k t) (dual_symm_respects k t)
    (group_respects σ true g) (group_respects σ false g)
  intro u
  change hodge M (action σ true g u) = (g.sign : k) • action σ false g (hodge M u)
  rw [hodge_action_full,← IsScalarTower.algebraMap_smul M (g.sign : k),map_intCast]


end Cech

end Septic.HasseWitt
