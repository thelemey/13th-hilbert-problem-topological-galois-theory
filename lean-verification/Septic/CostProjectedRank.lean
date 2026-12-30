import Septic.CostAbsoluteProjection
import Septic.CostCompositeControl
import Septic.CostEmbeddings

/-! Записка 60. §§2–3. Ранг образа любого стабилизатора через действие на сопряжённом поле. -/
namespace Septic.Cost
open Finset Torus Descent IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] {d : ℕ}
variable {P : Type} [Field P] [Algebra k P] {τ : A →* (P ≃ₐ[k] P)}
    {j : P →ₐ[k] Ω} {n : ℕ} {x : Fin n → P}
variable {D : IntermediateField k Ω} [CharZero k] [IsAlgClosed k]

theorem projected_rank [Finite A] {V : ValuationSubring Ω}
    (hu : Function.Injective τ) (hc : ConstantUnits k V)
    (ρ : U →* (Ω ≃ₐ[K] Ω)) (π : U →* A) (hi : Inertial V ((overBase K).comp ρ))
    (ha : ∀ g b, ρ g (j b) = j (τ (π g) b))
    (hn : ∀ t : Ω ≃ₐ[K] Ω, j.fieldRange.map (overBase K t).toAlgHom = j.fieldRange)
    (he : K ≤ E) (hd : Component E j.fieldRange D d) (t : Ω ≃ₐ[K] Ω) :
    Group.rank ((((extendScalars he).map t.toAlgHom).fixingSubgroup.comap ρ).map π) ≤ d := by
  let H := ((extendScalars he).map t.toAlgHom).fixingSubgroup.comap ρ
  let σ := ((overBase K).comp ρ).comp H.subtype
  have hh := hd.conjugate (overBase K t) (hn t)
  have ht : Inertial V σ := fun g => hi g.val
  refine hh.rank hc ht (π.subgroupMap H) (π.subgroupMap_surjective H) ?_ ?_
  · rintro g _ ⟨z,hz,rfl⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property (t z) ⟨z,hz,rfl⟩
  intro g
  constructor
  · intro h
    apply Subtype.ext
    apply hu
    apply AlgEquiv.ext
    intro b
    apply j.injective
    change j (τ (π g.val) b) = j (τ 1 b)
    rw [← ha,map_one]
    exact h _ ⟨b,rfl⟩
  rintro h _ ⟨b,rfl⟩
  have hz : π g.val = 1 := congrArg Subtype.val h
  change ρ g.val (j b) = j b
  rw [ha,hz,map_one];rfl

end Septic.Cost
