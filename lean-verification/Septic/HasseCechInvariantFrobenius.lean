import Septic.HasseCechFormulaFour

/-! Записка 55. §5. Сохранение инвариантов A₇ и биективность Фробениуса на полном пространстве (4). -/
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
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 80000
open scoped TensorProduct
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable [IsAlgClosed k]

theorem pair_bijective : Function.Bijective (pairFrob k) := by
  constructor
  · intro p q he
    exact Prod.ext (induced_bijective.1 (congrArg Prod.fst he))
      (induced_bijective.1 (congrArg Prod.snd he))
  intro p
  obtain ⟨x,hx⟩ := induced_bijective.2 p.1
  obtain ⟨y,hy⟩ := induced_bijective.2 p.2
  exact ⟨(x,y),Prod.ext hx hy⟩

noncomputable def invariantFrob :
    invariantTensor σ →ₛₗ[frobenius k 17] invariantTensor σ :=
  (formulaFour m σ hσ).toLinearMap.comp
    ((pairFrob k).comp (formulaFour m σ hσ).symm.toLinearMap)

theorem invariant_frob_val (x : invariantTensor σ) :
    (invariantFrob m σ hσ x).val = tensorFrob k t x.val := by
  change (formulaFour m σ hσ (pairFrob k ((formulaFour m σ hσ).symm x))).val = _
  rw [formula_four_phi,LinearEquiv.apply_symm_apply]

theorem invariant_frob_bijective : Function.Bijective (invariantFrob m σ hσ) :=
  (formulaFour m σ hσ).bijective.comp (pair_bijective.comp (formulaFour m σ hσ).symm.bijective)

include m hσ in
theorem bijective_on_tensor :
    Set.BijOn (tensorFrob k t) (invariantTensor σ) (invariantTensor σ) := by
  have he := invariant_frob_bijective m σ hσ
  refine ⟨fun x hx => ?_,fun x hx y hy h => ?_,fun y hy => ?_⟩
  · exact (invariant_frob_val m σ hσ ⟨x,hx⟩) ▸ (invariantFrob m σ hσ ⟨x,hx⟩).property
  · have hh : invariantFrob m σ hσ ⟨x,hx⟩ = invariantFrob m σ hσ ⟨y,hy⟩ :=
      Subtype.ext (by rw [invariant_frob_val,invariant_frob_val];exact h)
    exact congrArg Subtype.val (he.1 hh)
  obtain ⟨x,hx⟩ := he.2 ⟨y,hy⟩
  exact ⟨x.val,x.property,(invariant_frob_val m σ hσ x).symm.trans (congrArg Subtype.val hx)⟩


end Cech

end Septic.HasseWitt
