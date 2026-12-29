import Septic.MonodromyArtin

/-! Записка 53. Поле кривой внутри общего надполя. Спуск с заменой кривой при устойчивости под действием конечной группы. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))

structure FaithfulCurve (ρ : A7 →* (X ≃ₐ[k] X)) (C : IntermediateField k X) : Prop where
  curve : CurveField k C
  stable : ∀ g, ∀ a ∈ C, ρ g a ∈ C
  faithful : ∀ g, (∀ a ∈ C, ρ g a = a) → g = 1

variable {ρ σ}

theorem FaithfulCurve.fixed (h : FaithfulCurve ρ C)
    (hs : ∀ r, ∀ a ∈ C, σ r a ∈ C)
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) :
    FaithfulCurve ρ (C ⊓ fixedField σ.range) := by
  let α := restricted ρ C h.stable
  let β := restricted σ C hs
  have ha : Function.Injective α := by
    intro g r he
    apply inv_mul_eq_one.mp
    have hh : α (g⁻¹*r) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    exact h.faithful _ (fun x hx => congrArg Subtype.val
      (DFunLike.congr_fun hh (⟨x,hx⟩ : C)))
  have hb (g r) (x : C) : α g (β r x) = β r (α g x) := Subtype.ext (hc _ _ _)
  let F := fixedField β.range
  have he (x : C) : x ∈ F ↔ x.val ∈ fixedField σ.range := by
    rw [show F = fixedField β.range from rfl,mem_fixedField_iff,mem_fixedField_iff]
    constructor
    · rintro hx _ ⟨r,rfl⟩
      exact congrArg Subtype.val (hx (β r) ⟨r,rfl⟩)
    · rintro hx _ ⟨r,rfl⟩
      exact Subtype.ext (hx (σ r) ⟨r,rfl⟩)
  have heq : C ⊓ fixedField σ.range = F.map C.val := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,(he _).mpr hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,(he _).mp hy⟩
  constructor
  · rw [heq]
    have hf := fixed_curve β h.curve
    have hfg : (F.map C.val).FG := by
      obtain ⟨S,hS,hS'⟩ := fg_def.mp (subfield_fg h.curve.fg F)
      rw [← hS',adjoin_map]
      exact fg_adjoin_of_finite (hS.image _)
    exact ⟨top_fg hfg,(F.equivMap C.val).trdeg_eq.symm.trans hf.trdeg⟩
  · rintro g x ⟨hx,hy⟩
    refine ⟨h.stable g _ hx,(mem_fixedField_iff _ _).mpr ?_⟩
    rintro _ ⟨r,rfl⟩
    rw [← hc,(mem_fixedField_iff _ _).mp hy (σ r) ⟨r,rfl⟩]
  · intro g hg
    exact faithful_on_fixed α β ha hb g (fun x hx =>
      Subtype.ext (hg x.val ⟨x.property,(he x).mp hx⟩))

end Septic.Monodromy
