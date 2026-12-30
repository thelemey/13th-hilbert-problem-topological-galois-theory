import Septic.CostCompositeControl
import Septic.CurveChoice

/-! Записка 60. §3. Если при спуске забыто действие группы, поле образа можно расширить внутри той же компоненты. -/
namespace Septic.Cost
open Torus HasseWitt IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {D E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] {σ : U →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω}
variable {L : IntermediateField k Ω} {d : ℕ}

theorem algebraic_component (B : IntermediateField k E) (hb : Algebra.trdeg k B ≤ d)
    (hn : ∀ s : Ω ≃ₐ[k] Ω, (∀ a ∈ E, s a = a) → ∀ z ∈ L, s z ∈ L)
    (he : E ⊔ D = E ⊔ L) (ha : ∀ x ∈ D, IsAlgebraic B x) :
    ∃ T : IntermediateField k Ω, D ≤ T ∧ Component E L T d ∧ ∀ x ∈ T, IsAlgebraic B x := by
  let C := (algebraicClosure B Ω).restrictScalars k
  let T := C ⊓ (E ⊔ L)
  have hl : D ≤ T := le_inf (fun x hx => mem_algebraicClosure_iff.mpr (ha x hx))
    (by rw [← he];exact le_sup_right)
  refine ⟨T,hl,⟨?_,?_,?_⟩,fun _ h => mem_algebraicClosure_iff.mp h.1⟩
  · have hi : T ≤ C := inf_le_left
    have ht : Algebra.trdeg k T ≤ Algebra.trdeg k (algebraicClosure B Ω) :=
      trdeg_le_of_injective (inclusion hi) (inclusion hi).injective
    rw [Curve.closure_dimension] at ht
    exact ht.trans hb
  · exact le_antisymm (sup_le le_sup_left inf_le_right)
      (by rw [← he];exact sup_le_sup_left hl _)
  intro s hs x hx
  let g : Ω →ₐ[B] Ω := ⟨s.toRingEquiv.toRingHom,fun c => hs c.val.val c.val.property⟩
  refine ⟨mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp hx.1).algHom g),?_⟩
  have hm : (E ⊔ L).map s.toAlgHom ≤ E ⊔ L := by
    rw [IntermediateField.map_sup]
    apply sup_le_sup
    · rintro _ ⟨a,ha,rfl⟩
      change s a ∈ E
      rwa [hs a ha]
    rintro _ ⟨a,ha,rfl⟩
    exact hn s hs a ha
  exact hm ⟨x,hx.2,rfl⟩

end Septic.Cost
