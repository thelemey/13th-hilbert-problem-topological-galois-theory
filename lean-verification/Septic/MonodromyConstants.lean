import Septic.MonodromyComposite
import Septic.Simple

/-! Записка 53. §10. Точное действие на промежуточном поле порождает всё поле над неподвижным. -/
namespace Septic.Monodromy
open IntermediateField Module
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {M P A B : IntermediateField k X} {ρ : A7 →* (X ≃ₐ[k] X)}

variable (hs : ∀ g, ∀ x ∈ P, ρ g x ∈ P)
include hs

theorem fixed_or_faithful :
    P ≤ below ρ ⊤ ∨ Function.Injective (restricted ρ P hs) := by
  letI := simple_A7
  let α := restricted ρ P hs
  rcases (show α.ker.Normal from inferInstance).eq_bot_or_eq_top with h|h
  · exact Or.inr ((MonoidHom.ker_eq_bot_iff α).mp h)
  · left
    apply (le_below ρ).mpr
    intro g _ x hx
    have hg : g ∈ α.ker := h.symm ▸ (show g ∈ (⊤ : Subgroup A7) from trivial)
    exact congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨x,hx⟩ : P))

theorem generated_by_faithful (hm : ∀ g, ∀ x ∈ M, ρ g x ∈ M)
    (hp : P ≤ M) (hi : Function.Injective (restricted ρ P hs)) :
    M = (M ⊓ below ρ ⊤) ⊔ P := by
  let σ := restricted ρ M hm
  let E := M ⊓ below ρ ⊤
  have he (g) (a : P) : σ g (inclusion hp a) = inclusion hp (restricted ρ P hs g a) := rfl
  have ht := composite hi he ⊥
  have ht' : below σ ⊥ = ⊤ := by rw [below,Subgroup.map_bot,fixedField_bot]
  rw [ht'] at ht
  have hc : (⊤ : IntermediateField k M) ≤ (E ⊔ P).comap M.val := by
    rw [ht]
    apply sup_le
    · intro a ha
      have hh : a.val ∈ below ρ ⊤ := by
        apply (mem_fixedField_iff _ _).mpr
        rintro _ ⟨g,hg,rfl⟩
        exact congrArg Subtype.val ((le_below σ (H:=⊤)).mp le_rfl hg a ha)
      exact (show E ≤ E ⊔ P from le_sup_left) (show a.val ∈ E from ⟨a.property,hh⟩)
    · rintro _ ⟨a,_,rfl⟩
      exact (show P ≤ E ⊔ P from le_sup_right) a.property
  exact le_antisymm (fun x hx => hc (show (⟨x,hx⟩ : M) ∈ (⊤ : IntermediateField k M)
    from trivial)) (sup_le inf_le_left hp)

theorem faithful_constants (hi : Function.Injective (restricted ρ P hs)) :
    ∃ (Q : IntermediateField k P) (π : A7 ≃* (P ≃ₐ[Q] P)),
      IsGalois Q P ∧ Q.map P.val = P ⊓ below ρ ⊤ ∧ finrank Q P = 2520 ∧
      ∀ g (x : P), (π g x).val = ρ g x.val := by
  let α := restricted ρ P hs
  let H := α.range
  letI : Finite H := Finite.of_surjective α.rangeRestrict α.rangeRestrict_surjective
  let Q := fixedField H
  let π : A7 ≃* (P ≃ₐ[Q] P) := (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv H P)
  letI : IsGalois Q P := IsGalois.of_fixed_field P H
  letI : FiniteDimensional Q P :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield H P) P)
  refine ⟨Q,π,inferInstance,?_,?_,fun _ _ => rfl⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.property,(mem_fixedField_iff _ _).mpr ?_⟩
      rintro _ ⟨g,_,rfl⟩
      exact congrArg Subtype.val ((mem_fixedField_iff _ _).mp hy (α g) ⟨g,rfl⟩)
    · rintro ⟨hx,hh⟩
      refine ⟨⟨x,hx⟩,(mem_fixedField_iff _ _).mpr ?_,rfl⟩
      rintro _ ⟨g,rfl⟩
      exact Subtype.ext ((le_below ρ (H:=⊤)).mp le_rfl (show g ∈ (⊤ : Subgroup A7)
        from trivial) x hh)
  · rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr π.toEquiv,order_A7]

end Septic.Monodromy
