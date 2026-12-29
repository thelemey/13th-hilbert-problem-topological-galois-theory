import Septic.MonodromyJoint
import Septic.MonodromyArithmetic
import Septic.StageDegrees

/-! Записка 53. §7. Соединение нуля из записки 50 и спуска по стабилизатору поля двойных отношений. -/
namespace Septic.Monodromy
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {K E D F₁ F₀ R B : IntermediateField k X} {L : IntermediateField K X}
variable {Γ Y : Type} [Group Γ] [Finite Γ] [Field Y] [Algebra k Y]
    {ρ : A7 →* (X ≃ₐ[k] X)} {σ : Γ →* (X ≃ₐ[k] X)}
    {τ : Γ →* (Y ≃ₐ[k] Y)} {j : Y →ₐ[k] X}
    {Q : IntermediateField k D} {π : A7 ≃* (D ≃ₐ[Q] D)}

theorem degree_image (Q : IntermediateField k D) :
    extensionDegree (Q.map D.val) D = finrank Q D := by
  have hh : Q.map D.val ≤ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  rw [degree_eq hh]
  letI : Algebra (Q.map D.val) D := (inclusion hh).toAlgebra
  exact (Algebra.finrank_eq_of_equiv_equiv (equivMap Q D.val).toRingEquiv (RingEquiv.refl D)
    (by ext;rfl)).symm

variable [IsGalois Q D]
    (hp : ∀ g (x : D), (π g x).val = ρ g x.val)
    (h : FieldChain L D F₁ F₀)
    (hf : F₁ ≤ below ρ ⊤)
include hp h hf

theorem fixed_right : F₁ ⊓ D = Q.map D.val := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite Q D
  have ha : F₁ ⊓ D ≤ Q.map D.val := by
    intro x hx
    let a : D := ⟨x,hx.2⟩
    have hh : a ∈ Set.range (algebraMap Q D) := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro t
      obtain ⟨g,rfl⟩ := π.surjective t
      exact Subtype.ext ((hp g a).trans ((le_below ρ).mp hf
        (show g ∈ (⊤ : Subgroup A7) from trivial) _ hx.1))
    obtain ⟨b,hb⟩ := hh
    exact ⟨b.val,b.property,congrArg Subtype.val hb⟩
  have hb : Q.map D.val ≤ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have he := degree_mul ha hb
  rw [degree_image,← IsGalois.card_aut_eq_finrank,← Nat.card_congr π.toEquiv,h.fixed] at he
  exact eq_of_degree_one ha (Nat.eq_of_mul_eq_mul_right Nat.card_pos (he.trans (one_mul _).symm))

variable (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) (hl : L.restrictScalars k ≤ below σ ⊤)
    (hi : Function.Injective τ) (hj : ∀ g y, σ g (j y) = j (τ g y))
    (ht : ∀ g y, ρ g (j y) = j y)
include hc hl hi hj ht

theorem recover :
    let E := below ρ ⊤ ⊓ below σ ⊤
    E ⊔ (F₁ ⊓ (L.restrictScalars k ⊔ D)) = E ⊔ (below τ (fixes σ D)).map j := by
  intro E
  have hs : (below τ (fixes σ D)).map j ≤ below ρ ⊤ := by
    apply (le_below _).mpr
    rintro g _ _ ⟨x,_,rfl⟩
    exact ht _ _
  apply le_antisymm
  · apply sup_le le_sup_left
    unfold E
    rw [joint_composite σ hc hs,fixes_map hj,fixes_below hi]
    have hm : below σ ⊤ ≤ below σ (fixes σ D) := by
      rw [below_fixes]
      exact le_sup_left
    exact le_inf (inf_le_left.trans hf)
      (inf_le_right.trans (sup_le (hl.trans hm) ((le_below σ).mpr le_rfl)))
  · unfold E
    rw [← quotient_composite hc hp hi hj ht,← fixed_right hp h hf]
    exact sup_le_sup_left (le_inf inf_le_left (inf_le_right.trans le_sup_right)) _

end Septic.Monodromy
