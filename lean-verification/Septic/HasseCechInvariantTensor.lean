import Septic.HasseCechRepresentation
import Septic.HasseCechParity

/-! Записка 55. §3. Пространство инвариантов A₇ в H¹(X,𝒪) ⊗ ∧²U и абсолютный Фробениус. -/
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
open scoped TensorProduct
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev Full (k : Type) [Field k] [Algebra k M] (t : M) :=
  (scalar k t).Coh ⊗[k] Exterior k false

noncomputable def tensorOp (g : Perm Label) : Full k t →ₗ[k] Full k t :=
  TensorProduct.map (group_scalar σ g).coh (act k false g)

theorem tensor_op (g : Perm Label) (y : Full k t) :
    (group_respects σ false g).coh (tensorIso k t false y) =
      tensorIso k t false (tensorOp σ g y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b u => exact tensor_action σ g b u
  | add y z hy hz => rw [map_add,map_add,hy,hz,map_add,map_add]

noncomputable def invariantTensor : Submodule k (Full k t) where
  carrier := {u | ∀ g : A7, tensorOp σ g.val u = u}
  zero_mem' := fun g => map_zero _
  add_mem' hu hv := fun g => by rw [map_add,hu g,hv g]
  smul_mem' c u hu := fun g => by rw [map_smul,hu g]

theorem invariant_iff (y : Full k t) :
    y ∈ invariantTensor σ ↔ (sym m σ hσ false).even (tensorIso k t false y) := by
  constructor
  · intro h g hg
    exact (tensor_op σ g y).trans
      (congrArg (tensorIso k t false) (h ⟨g,Perm.mem_alternatingGroup.mpr hg⟩))
  intro h g
  apply (tensorIso k t false).injective
  rw [← tensor_op]
  exact h g.val (Perm.mem_alternatingGroup.mp g.property)

noncomputable def tensorFrob (k : Type) [Field k] [CharP k 17] [Algebra k M] (t : M) :
    Full k t →ₛₗ[frobenius k 17] Full k t :=
  (tensorIso k t false).symm.toLinearMap.comp
    ((phi_respects k t false).coh.comp (tensorIso k t false).toLinearMap)

theorem frob_tensor (y : Full k t) :
    tensorIso k t false (tensorFrob k t y) =
      (phi_respects k t false).coh (tensorIso k t false y) :=
  (tensorIso k t false).apply_symm_apply _

theorem frob_simple (b : (scalar k t).Coh) (u : Exterior k false) :
    tensorFrob k t (b ⊗ₜ[k] u) = (scalar_frob_respects k t).coh b ⊗ₜ[k] Wedges.phi k false u := by
  apply (tensorIso k t false).injective
  rw [frob_tensor,tensor_phi]


end Cech

end Septic.HasseWitt
