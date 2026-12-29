import Septic.HasseCechSpaces
import Septic.HasseCechClassInstances
import Septic.HasseFieldAction

/-! Записка 55. §3. Перестановки и Фробениус определяют отображения полных комплексов. -/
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

omit [CharP k 17] [CharP M 17] in
theorem scalar_preserves (g : Perm Label) (P : ℤᵐ⁰ → Prop) {y : M}
    (hy : y ∈ scalarSpace k t P) : σ g y ∈ scalarSpace k t P := by
  intro w hw
  have he : ((σ g).symm • w).val t = w.val t := congrArg w.val (Ninety.fixes (σ g))
  exact hy ((σ g).symm • w) (he.symm ▸ hw)

theorem action_preserves (g : Perm Label) (P : ℤᵐ⁰ → Prop) {y : Exterior M four}
    (hy : y ∈ tensorSpace k t four P) : action σ four g y ∈ tensorSpace k t four P := by
  rw [tensor_iff] at hy ⊢
  intro w hw
  have he : ((σ g).symm • w).val t = w.val t := congrArg w.val (Ninety.fixes (σ g))
  exact action_integral σ g (hy _ (he.symm ▸ hw))

theorem group_respects (four : Bool) (g : Perm Label) :
    (vectors k t four).Respects (vectors k t four) (actLinear σ four g) :=
  ⟨fun _ h => action_preserves σ g (· ≤ 1) h,fun _ h => action_preserves σ g (1 ≤ ·) h,
    fun _ h => action_preserves σ g (· = 1) h⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def phiLinear (k : Type) [Field k] [CharP k 17] (M : Type) [Field M]
    [Algebra k M] [CharP M 17] (four : Bool) :
    Exterior M four →ₛₗ[frobenius k 17] Exterior M four where
  toFun := Wedges.phi M four
  map_add' := (Wedges.phi M four).map_add
  map_smul' c x := by
    rw [← IsScalarTower.algebraMap_smul M,LinearMap.map_smulₛₗ,
      ← IsScalarTower.algebraMap_smul M (frobenius k 17 c),frobenius_def,frobenius_def,map_pow]

omit [CharP k 17] in
theorem phi_preserves (P : ℤᵐ⁰ → Prop) {y : Exterior M four}
    (hy : y ∈ tensorSpace k t four P) : Wedges.phi M four y ∈ tensorSpace k t four P :=
  fun I w hw => frobenius_integral (fun J => hy J w hw) I

theorem phi_respects (k : Type) [Field k] [CharP k 17] [Algebra k M] (t : M) (four : Bool) :
    (vectors k t four).Respects (vectors k t four) (phiLinear k M four) :=
  ⟨fun _ h => phi_preserves (· ≤ 1) h,fun _ h => phi_preserves (1 ≤ ·) h,
    fun _ h => phi_preserves (· = 1) h⟩


end Cech

end Septic.HasseWitt
