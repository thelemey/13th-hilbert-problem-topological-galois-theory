import Septic.CostRestrictedRank

/-! Записка 60. §3. Устойчивое подполе, порождающее компоненту вместе с базой, сохраняет ядро действия. -/
namespace Septic.Cost
open Torus HasseWitt IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {D E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] {σ : U →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω}
variable {L : IntermediateField k Ω} {d : ℕ}

structure Component (E L D : IntermediateField k Ω) (d : ℕ) : Prop where
  dim : Algebra.trdeg k D ≤ d
  composite : E ⊔ D = E ⊔ L
  stable : ∀ s : Ω ≃ₐ[k] Ω, (∀ a ∈ E, s a = a) → ∀ z ∈ D, s z ∈ D

theorem fixed_composite {s : Ω ≃ₐ[k] Ω} (h : ∀ a ∈ E, s a = a) :
    (∀ a ∈ E ⊔ D, s a = a) ↔ ∀ a ∈ D, s a = a := by
  refine ⟨fun h' a ha => h' a ((show D ≤ E ⊔ D from le_sup_right) ha),fun hd => ?_⟩
  have he : s ∈ (E ⊔ D).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr h,
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr hd⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp he

theorem Component.kernel (h : Component E L D d) {s : Ω ≃ₐ[k] Ω}
    (hs : ∀ a ∈ E, s a = a) :
    (∀ z ∈ D, s z = z) ↔ ∀ z ∈ L, s z = z := by
  rw [← fixed_composite hs, h.composite, fixed_composite hs]

theorem Component.conjugate (h : Component E L D d) (t : Ω ≃ₐ[k] Ω)
    (ht : L.map t.toAlgHom = L) :
    Component (E.map t.toAlgHom) L (D.map t.toAlgHom) d := by
  constructor
  · rw [← (D.equivMap _).trdeg_eq]
    exact h.dim
  · rw [← IntermediateField.map_sup,h.composite,IntermediateField.map_sup,ht]
  intro s hs
  have he (z) (hz : z ∈ E) : (t.trans (s.trans t.symm)) z = z := by
    change t.symm (s (t z)) = z
    rw [hs (t z) ⟨z,hz,rfl⟩,t.symm_apply_apply]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,h.stable _ he z hz,t.apply_symm_apply _⟩

theorem Component.rank [Finite A] [CharZero k] [IsAlgClosed k]
    (h : Component E L D d) (hc : ConstantUnits k V) (hi : Inertial V σ)
    (π : U →* A) (hp : Function.Surjective π) (he : ∀ g, ∀ a ∈ E, σ g a = a)
    (hk : ∀ g, (∀ a ∈ L, σ g a = a) ↔ π g = 1) : Group.rank A ≤ d := by
  have hr := restricted_rank hc hi (fun g => h.stable _ (he g)) π hp
    (fun g => (h.kernel (he g)).trans (hk g))
  exact Nat.cast_le.mp (hr.trans h.dim)

end Septic.Cost
