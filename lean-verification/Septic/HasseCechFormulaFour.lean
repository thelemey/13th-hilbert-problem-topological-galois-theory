import Septic.HasseCechBoth
import Septic.HasseCechInvariantTensor

/-! Записка 55. §3. Разложение (4) над произвольным алгебраически замкнутым полем характеристики 17. -/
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 80000
open scoped TensorProduct
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable [IsAlgClosed k]

noncomputable def toTensor : PairH k →ₗ[k] invariantTensor σ where
  toFun p := ⟨(tensorIso k t false).symm (both m σ hσ p),by
    rw [invariant_iff m σ hσ,LinearEquiv.apply_symm_apply,← both_range]
    exact ⟨p,rfl⟩⟩
  map_add' p q := Subtype.ext (by
    change (tensorIso k t false).symm (both m σ hσ (p+q)) = _ + _
    rw [LinearMap.map_add,LinearEquiv.map_add])
  map_smul' c p := Subtype.ext (by
    change (tensorIso k t false).symm (both m σ hσ (c • p)) = _ • _
    rw [LinearMap.map_smul,LinearEquiv.map_smul];rfl)

theorem to_tensor_eq (p : PairH k) :
    tensorIso k t false (toTensor m σ hσ p).val = both m σ hσ p :=
  (tensorIso k t false).apply_symm_apply _

theorem to_tensor_bijective : Function.Bijective (toTensor m σ hσ) := by
  constructor
  · intro p q he
    apply both_injective m σ hσ
    rw [← to_tensor_eq,← to_tensor_eq,he]
  intro y
  obtain ⟨p,hp⟩ := (both_range m σ hσ _).mpr ((invariant_iff m σ hσ y.val).mp y.property)
  refine ⟨p,Subtype.ext ((tensorIso k t false).injective ?_)⟩
  rw [to_tensor_eq,hp]

noncomputable def formulaFour : PairH k ≃ₗ[k] invariantTensor σ :=
  LinearEquiv.ofBijective _ (to_tensor_bijective m σ hσ)

theorem formula_four_phi (p : PairH k) :
    (formulaFour m σ hσ (pairFrob k p)).val = tensorFrob k t (formulaFour m σ hσ p).val := by
  change (toTensor m σ hσ (pairFrob k p)).val = tensorFrob k t (toTensor m σ hσ p).val
  apply (tensorIso k t false).injective
  rw [frob_tensor,to_tensor_eq,to_tensor_eq,both_phi]

include m hσ in
theorem dimension_invariant : finrank k (invariantTensor σ) = 285 := by
  letI : Module.Finite k (H1 k false) :=
    Module.Finite.of_surjective _ (modes k false).symm.surjective
  letI : Module.Finite k (H1 k true) :=
    Module.Finite.of_surjective _ (modes k true).symm.surjective
  rw [← (formulaFour m σ hσ).finrank_eq]
  change finrank k (H1 k false × H1 k true) = 285
  rw [Module.finrank_prod,dimensions,dimensions]
  rfl


end Cech

end Septic.HasseWitt
