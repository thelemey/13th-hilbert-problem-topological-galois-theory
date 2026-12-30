import Septic.CostFixed

/-! Записка 60. §3. Ограничение автоморфизма на поле накрытия задаётся одним элементом группы одновременно на всех элементах. -/
namespace Septic.Cost
open Torus Descent IntermediateField
open scoped Classical IntermediateField
variable {k Ω P G : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    [Group G] [Finite G] {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] Ω}
    {E : IntermediateField k Ω} {d : ℕ}

theorem uniform_restriction [CharZero k] (he : base ρ j ≤ E) (s : Ω ≃ₐ[k] Ω)
    (hs : ∀ a ∈ E, s a = a) : ∃ g : G, ∀ b, s (j b) = j (ρ g b) := by
  let C := fixedField ρ.range
  letI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : FiniteDimensional C P :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield ρ.range P) P)
  let t : Ω ≃ₐ[base ρ j] Ω := AlgEquiv.ofRingEquiv (f:=s.toRingEquiv)
    fun c => hs c.val (he c.property)
  obtain ⟨z,hz⟩ := Field.exists_primitive_element C P
  obtain ⟨g,hg⟩ := full_normal t z
  refine ⟨g,fun b => ?_⟩
  have hb : b ∈ C⟮z⟯ := by rw [hz];trivial
  induction hb using adjoin_induction with
  | mem a ha => rw [Set.mem_singleton_iff.mp ha];exact hg
  | algebraMap a =>
    have h : ρ g a.val = a.val := (mem_fixedField_iff _ _).mp a.property _ ⟨g,rfl⟩
    change s (j a.val) = j (ρ g a.val)
    rw [h]
    exact hs _ (he ⟨_,a.property,rfl⟩)
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb,map_mul,map_mul]
  | inv a _ ha => rw [map_inv₀,map_inv₀,ha,map_inv₀,map_inv₀]

theorem normal_over [CharZero k] (he : base ρ j ≤ E) (s : Ω ≃ₐ[k] Ω)
    (hs : ∀ a ∈ E, s a = a) : ∀ z ∈ j.fieldRange, s z ∈ j.fieldRange := by
  obtain ⟨g,hg⟩ := uniform_restriction he s hs
  rintro _ ⟨b,rfl⟩
  exact ⟨ρ g b,(hg b).symm⟩

end Septic.Cost
