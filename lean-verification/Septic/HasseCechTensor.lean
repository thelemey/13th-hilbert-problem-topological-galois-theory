import Septic.HasseCechComponents
import Septic.HasseCechTensorBasis

/-! Записка 55. §3. Явное тензорное отождествление на когомологиях двух карт. -/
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

noncomputable def tensorIso (k : Type) [Field k] [CharP k 17] [Algebra k M] (t : M) (four : Bool) :
    ((scalar k t).Coh ⊗[k] Exterior k four) ≃ₗ[k] (vectors k t four).Coh :=
  (tensorCoordinates (scalar k t).Coh (standardCoordinates k four)).trans (decompose k t four).symm

noncomputable def simpleVector (b : M) (u : Exterior k four) : Exterior M four :=
  b • extendScalars (algebraMap k M) four u

theorem simple_coeff (b : M) (u : Exterior k four) (I : Parts four) :
    coefficient (Wedges.labels M) I (simpleVector b u) =
      coefficient (Wedges.labels k) I u • b := by
  rw [simpleVector,LinearMap.map_smul,standard_extension,smul_eq_mul,Algebra.smul_def,mul_comm]

noncomputable def simpleChain (b : (scalar k t).overlap) (u : Exterior k four) :
    (vectors k t four).overlap :=
  ⟨simpleVector b.val u,fun I => by
    rw [simple_coeff]
    exact (scalar k t).overlap.smul_mem _ b.property⟩

theorem tensor_on_class (b : (scalar k t).overlap) (u : Exterior k four) :
    tensorIso k t four ((scalar k t).classOf b ⊗ₜ[k] u) =
      (vectors k t four).classOf (simpleChain b u) := by
  apply (decompose k t four).injective
  rw [tensorIso,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  funext I
  rw [tensor_coordinates]
  change coefficient (Wedges.labels k) I u • (scalar k t).classOf b =
    (scalar k t).classOf ((component_preserves k t I).onOverlap (simpleChain b u))
  rw [← LinearMap.map_smul]
  exact congrArg (scalar k t).classOf (Subtype.ext (simple_coeff b.val u I).symm)


end Cech

end Septic.HasseWitt
