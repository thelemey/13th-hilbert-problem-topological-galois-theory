import Septic.TorusProjection
import Septic.TorusGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Записка 57. §§3–4. Делимость индекса стабилизатора и суммирование по всем орбитам. -/
namespace Septic.Torus
open Module
open scoped Classical
variable {G : Type} [Group G] {n m : ℕ}

theorem Projection.index_dvd (π : Projection G n) (H : Subgroup G)
    (h : ∀ g ∈ H, π.p g = 0) : 2^n ∣ H.index := by
  let f : G →* Signs n := {
    toFun := fun g => Multiplicative.ofAdd (π.p g)
    map_one' := by rw [π.one];rfl
    map_mul' := fun g h => by rw [π.mul];rfl }
  have hf : Function.Surjective f :=
    (Multiplicative.ofAdd : Bits n ≃ Signs n).surjective.comp π.onto
  have he : H ≤ (⊥ : Subgroup (Signs n)).comap f := by
    intro g hg
    change f g ∈ (⊥ : Subgroup (Signs n))
    rw [Subgroup.mem_bot]
    exact congrArg Multiplicative.ofAdd (h g hg)
  have hc := Subgroup.index_dvd_of_le he
  rwa [Subgroup.index_comap_of_surjective _ hf,Subgroup.index_bot,
    Nat.card_congr (Multiplicative.toAdd : Signs n ≃ Bits n),Nat.card_eq_fintype_card,bits_card] at hc

theorem dvd_card_of_stabilizers {T : Type} [Finite T] [Finite G] [MulAction G T]
    {d : ℕ} (h : ∀ t : T, d ∣ (MulAction.stabilizer G t).index) : d ∣ Nat.card T := by
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient G T)
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G T),Nat.card_sigma]
  exact Finset.dvd_sum fun t _ => h t.out

end Septic.Torus
