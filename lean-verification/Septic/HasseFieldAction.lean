import Septic.HasseTwistLattice
import Septic.HasseBranchTrace

/-! Записка 55. §3. Линейное над полем констант действие на сечениях и совместимость с Фробениусом. -/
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

omit [CharP k 17] in
theorem action_smul (g : Perm Label) (c : k) (x : Exterior M four) :
    action σ four g (c • x) = c • action σ four g x := by
  rw [← IsScalarTower.algebraMap_smul M,LinearMap.map_smulₛₗ]
  have he : (σ g).toRingEquiv.toRingHom (algebraMap k M c) = algebraMap k M c :=
    (σ g).commutes (⟨_,(k⟮t⟯).algebraMap_mem c⟩ : k⟮t⟯)
  rw [he,IsScalarTower.algebraMap_smul]

noncomputable def actLinear (four : Bool) (g : Perm Label) :
    Exterior M four →ₗ[k] Exterior M four where
  toFun := action σ four g
  map_add' := (action σ four g).map_add
  map_smul' := action_smul σ g

include m hσ

omit [CharP k 17] in
theorem action_one (x : Exterior M four) : action σ four 1 x = x := by
  apply (powerCoordinates m.roots.inj four).injective
  funext I
  change coefficient z I _ = coefficient z I x
  rw [action_coeff m σ hσ,map_one]
  rfl

omit [CharP k 17] in
theorem action_mul (g h : Perm Label) (x : Exterior M four) :
    action σ four (g*h) x = action σ four g (action σ four h x) := by
  apply (powerCoordinates m.roots.inj four).injective
  funext I
  change coefficient z I _ = coefficient z I _
  rw [action_coeff m σ hσ,action_coeff m σ hσ,action_coeff m σ hσ,map_mul]
  rfl

omit [CharP k 17] in
theorem action_phi (g : Perm Label) (x : Exterior M four) :
    action σ four g (phi M four x) = phi M four (action σ four g x) := by
  apply (powerCoordinates m.roots.inj four).injective
  funext J
  change coefficient z J _ = coefficient z J _
  rw [action_coeff m σ hσ,frobenius_section m.roots.inj m.roots.roots,
    frobenius_section m.roots.inj m.roots.roots,map_sum]
  apply sum_congr rfl
  intro I _
  rw [map_mul,map_pow,action_coeff m σ hσ]
  have he := eval_minor_matrix (k:=k) t J I
  rw [← he]
  exact congrArg (fun y => (σ g (coefficient z I x))^17 * y) ((σ g).commutes
    (⟨_,(mem_adjoin_simple_iff k _).mpr ⟨(wedgeMatrix (X:k[X]) J I).det,1,by rw [map_one,div_one];rfl⟩⟩ : k⟮t⟯))


end Wedges

end Septic.HasseWitt
