import Septic.CostIndices

/-! Записка 60. §2. Абсолютная группа может быть бесконечной. Коэффициенты кратностей остаются конечными и положительными. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {A U T : Type} [CommGroup A] [Finite A] [Group U] [Finite T] [MulAction U T] {d : ℕ}

theorem all_orbit_indices (π : U →* A) (hp : Function.Surjective π)
    (h : ∀ t : T, Group.rank ((MulAction.stabilizer U t).map π) ≤ d) :
    IndexSum A d (Nat.card T) := by
  let ι := MulAction.orbitRel.Quotient U T
  letI := Fintype.ofFinite ι
  let H (i : ι) := MulAction.stabilizer U i.out
  haveI hf (i : ι) : Finite (U ⧸ H i) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer U i.out)
  refine ⟨ι,inferInstance,fun i => (H i).map π,fun i => (H i).relIndex π.ker,
    fun i => h i.out,fun i => ?_,?_⟩
  · have hl := (Subgroup.index_ne_zero_of_finite (H:=H i))
    rw [index_projection π hp] at hl
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hl)
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer U T),Nat.card_sigma]
  exact sum_congr rfl fun i _ => index_projection π hp (H i)

end Septic.Cost
