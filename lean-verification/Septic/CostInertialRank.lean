import Septic.CostFreeValues
import Septic.CostLiftRank
import Septic.CostCharacterInjection
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Записка 60. §3. Ограничение ранга через полную группу характеров. -/
namespace Septic.Cost
open Finset Torus
open scoped Classical
variable {k D B : Type} [Field k] [Field D] [Algebra k D] [CommGroup B]
    {τ : B →* (D ≃ₐ[k] D)} {V : ValuationSubring D} {χ ψ : B →* kˣ} {z u : Dˣ}

theorem finite_quotient_rank [Finite B] (hc : ConstantUnits k V)
    (N : Subgroup V.ValueGroupˣ) {φ : B →* V.ValueGroupˣ ⧸ N} (hi : Function.Injective φ) :
    (Group.rank B : Cardinal) ≤ Algebra.trdeg k D := by
  obtain ⟨H,hf,hr⟩ := lift_rank N hi
  exact (Nat.cast_le.mpr hr).trans (free_values hc H)

theorem inertial_rank [Finite B] [CharZero k] [IsAlgClosed k]
    (ht : Function.Injective τ) (hc : ConstantUnits k V) (hi : Inertial V τ) :
    (Group.rank B : Cardinal) ≤ Algebra.trdeg k D := by
  obtain ⟨e,⟨he,_⟩,_⟩ := character_injection ht hc hi
  haveI : NeZero (Monoid.exponent B) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨α⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B k
  exact finite_quotient_rank (φ:=e.comp α.symm.toMonoidHom) hc _
    (he.comp α.symm.injective)

end Septic.Cost
