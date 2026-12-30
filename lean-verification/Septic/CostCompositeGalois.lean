import Septic.CostCompositeControl
import Septic.TorusInertiaSigns

/-! Записка 60. §3. Ограничение на композит и точное действие всей группы Галуа компоненты. -/
namespace Septic.Cost
open Torus HasseWitt IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {D E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] {σ : U →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω}
variable {L : IntermediateField k Ω} {d : ℕ}
variable [Normal E Ω]

def joined (E L : IntermediateField k Ω) : IntermediateField E Ω :=
  extendScalars (show E ≤ E ⊔ L from le_sup_left)

theorem joined_normal
    (hn : ∀ s : Ω ≃ₐ[k] Ω, (∀ a ∈ E, s a = a) → ∀ z ∈ L, s z ∈ L) :
    Normal E (joined E L) := by
  apply normal_iff_forall_map_le.mpr
  intro f
  let t := AlgEquiv.ofBijective f (AlgHom.normal_bijective E Ω Ω f)
  let s := overBase E t
  have he : ∀ a ∈ E, s a = a := overBase_fixes E t
  have hm : (E ⊔ L).map s.toAlgHom ≤ E ⊔ L := by
    rw [IntermediateField.map_sup]
    apply sup_le_sup
    · rintro _ ⟨a,ha,rfl⟩
      change s a ∈ E
      rwa [he a ha]
    rintro _ ⟨a,ha,rfl⟩
    exact hn s he a ha
  exact hm

omit [Normal E Ω] in
theorem joined_ker [Normal E (joined E L)] (s : Ω ≃ₐ[E] Ω) :
    (∀ a ∈ L, s a = a) ↔ AlgEquiv.restrictNormalHom (joined E L) s = 1 := by
  have he := fixed_composite (D:=L) (overBase_fixes E s)
  refine he.symm.trans ⟨fun h => AlgEquiv.ext fun a => Subtype.ext ?_,fun h a ha => ?_⟩
  · rw [AlgEquiv.restrictNormalHom_apply]
    exact h a.val a.property
  let z : joined E L := ⟨a,ha⟩
  have ht := AlgEquiv.restrictNormalHom_apply (joined E L) s z
  rw [h] at ht
  exact ht.symm

theorem Component.faithful (h : Component E L D d) [Normal E (joined E L)] :
    ∃ τ : (joined E L ≃ₐ[E] joined E L) →* (D ≃ₐ[k] D), Function.Injective τ ∧
      ∀ s : Ω ≃ₐ[E] Ω, ∀ z : D, (τ (AlgEquiv.restrictNormalHom (joined E L) s) z).val = s z.val :=
  restricted_action (σ:=overBase E) (D:=D) (fun s => h.stable _ (overBase_fixes E s))
    (AlgEquiv.restrictNormalHom (joined E L)) (AlgEquiv.restrictNormalHom_surjective Ω)
    fun s => (h.kernel (overBase_fixes E s)).trans (joined_ker s)

end Septic.Cost
