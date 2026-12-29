import Septic.HasseCechFieldMaps
import Septic.HasseCechTensor
import Septic.HasseNaturalAction
import Septic.HasseSystemAction

/-! Записка 55. §3. Диагональное действие и полулинейный Фробениус на H¹(X,𝒪) ⊗ ∧ʳU. -/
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

omit [CharP k 17] [CharP M 17] in
theorem group_scalar (g : Perm Label) :
    (scalar k t).Respects (scalar k t) (fullAction σ g).toLinearMap :=
  ⟨fun _ h => scalar_preserves σ g (· ≤ 1) h,fun _ h => scalar_preserves σ g (1 ≤ ·) h,
    fun _ h => scalar_preserves σ g (· = 1) h⟩

theorem group_simple (g : Perm Label) (b : M) (u : Exterior k four) :
    action σ four g (simpleVector b u) = simpleVector (σ g b) (act k four g u) := by
  rw [simpleVector,simpleVector,LinearMap.map_smulₛₗ,action,Wedges.diagonal,LinearMap.comp_apply,
    fixed_constants (algebraMap k M) (fun c => (fullAction σ g).commutes c),permute_scalars]
  rfl

theorem tensor_action (g : Perm Label) (b : (scalar k t).Coh) (u : Exterior k four) :
    (group_respects σ four g).coh (tensorIso k t four (b ⊗ₜ[k] u)) =
      tensorIso k t four ((group_scalar σ g).coh b ⊗ₜ[k] act k four g u) := by
  obtain ⟨a,rfl⟩ := (scalar k t).onto b
  rw [tensor_on_class,Charts.Respects.on_class,Charts.Respects.on_class,tensor_on_class]
  exact congrArg (vectors k t four).classOf (Subtype.ext (group_simple σ g a.val u))

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def scalarFrob (k : Type) [Field k] [CharP k 17] (M : Type) [Field M]
    [CharP M 17] [Algebra k M] : M →ₛₗ[frobenius k 17] M where
  toFun := frobenius M 17
  map_add' := map_add _
  map_smul' c x := by simp [Algebra.smul_def,frobenius_def,mul_pow]

theorem scalar_frob_respects (k : Type) [Field k] [CharP k 17] [Algebra k M] (t : M) :
    (scalar k t).Respects (scalar k t) (scalarFrob k M) := by
  have he (P : ℤᵐ⁰ → Prop) (b : M) (hb : b ∈ scalarSpace k t P) :
      scalarFrob k M b ∈ scalarSpace k t P := by
    intro w hw
    change w.val (b^17) ≤ 1
    rw [map_pow]
    exact pow_le_one₀ zero_le' (hb w hw)
  exact ⟨he (· ≤ 1),he (1 ≤ ·),he (· = 1)⟩

theorem phi_simple (b : M) (u : Exterior k four) :
    Wedges.phi M four (simpleVector b u) = simpleVector (b^17) (Wedges.phi k four u) := by
  rw [simpleVector,simpleVector,LinearMap.map_smulₛₗ,phi_scalars,frobenius_def]

theorem tensor_phi (b : (scalar k t).Coh) (u : Exterior k four) :
    (phi_respects k t four).coh (tensorIso k t four (b ⊗ₜ[k] u)) =
      tensorIso k t four ((scalar_frob_respects k t).coh b ⊗ₜ[k] Wedges.phi k four u) := by
  obtain ⟨a,rfl⟩ := (scalar k t).onto b
  rw [tensor_on_class,Charts.Respects.on_class,Charts.Respects.on_class,tensor_on_class]
  exact congrArg (vectors k t four).classOf (Subtype.ext (phi_simple a.val u))


end Cech

end Septic.HasseWitt
