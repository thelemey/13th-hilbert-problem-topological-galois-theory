import Septic.OneStep
import Septic.Tower

/-! Записки 02 и 39. Связь между абстрактным критерием об одном шаге
и башнями подполей в фиксированном объемлющем поле Ω. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {E B K L : IntermediateField k Ω}

/-- Algebraicity is independent of whether the parameter field is
viewed in E or directly in Ω. -/
theorem algebraic_lift (F : IntermediateField k E) (x : Ω) :
    IsAlgebraic (lift F) x ↔ IsAlgebraic F x := by
  constructor
  · intro h
    letI : Algebra (lift F) F := (liftAlgEquiv F).symm.toAlgHom.toAlgebra
    letI : IsScalarTower (lift F) F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact h.tower_top F
  · intro h
    letI : Algebra F (lift F) := (liftAlgEquiv F).toAlgHom.toAlgebra
    letI : IsScalarTower F (lift F) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact h.tower_top (lift F)

theorem step_iff_adjoin :
    Step E B ↔ ∃ F : IntermediateField k E, Algebra.trdeg k F < 3 ∧
      ∃ x : Ω, IsAlgebraic F x ∧ B = (E⟮x⟯).restrictScalars k := by
  constructor
  · rintro ⟨D,hd,ht,x,hx,hb⟩
    refine ⟨restrict hd, ?_, x, ?_, ?_⟩
    · rwa [← (restrict_algEquiv hd).trdeg_eq]
    · rwa [← algebraic_lift, lift_restrict]
    · rwa [restrictScalars_adjoin_eq_sup]
  · rintro ⟨F,ht,x,hx,hb⟩
    refine ⟨lift F, lift_le F, ?_, x, (algebraic_lift F x).mpr hx, ?_⟩
    · rwa [← (liftAlgEquiv F).trdeg_eq]
    · rwa [restrictScalars_adjoin_eq_sup] at hb

theorem Step.finite (h : Step E B) : FiniteDimensional E (extendScalars h.le) := by
  obtain ⟨F,_,x,hx,rfl⟩ := step_iff_adjoin.mp h
  exact IntermediateField.adjoin.finiteDimensional (hx.tower_top E).isIntegral

variable (E) (M : IntermediateField E Ω)

/-- Detect a drop by intersection, using the original definition of Step. -/
theorem drops_iff_step :
    Drops k E M Ω ↔ ∃ B : IntermediateField k Ω,
      Step E B ∧ ¬ B ⊓ M.restrictScalars k ≤ E := by
  constructor
  · rintro ⟨F,hd,x,hx,z,hz,hm⟩
    refine ⟨_, step_iff_adjoin.mpr ⟨F,hd,x,hx,rfl⟩, ?_⟩
    intro h
    have hz' : (z : Ω) ∈ E := h (show (z : Ω) ∈ _ ⊓ _ from ⟨hm,z.property⟩)
    exact hz (mem_bot.mpr ⟨⟨z,hz'⟩,Subtype.ext rfl⟩)
  · rintro ⟨B,hb,h⟩
    obtain ⟨F,hd,x,hx,rfl⟩ := step_iff_adjoin.mp hb
    obtain ⟨z,hz,he⟩ := Set.not_subset.mp h
    refine ⟨F,hd,x,hx,⟨z,hz.2⟩,?_,hz.1⟩
    intro hm
    obtain ⟨a,ha⟩ := mem_bot.mp hm
    have heq : (a : Ω) = z := congrArg Subtype.val ha
    exact he (heq ▸ a.property)

theorem step_of_primitive (F : IntermediateField k E) (hd : Algebra.trdeg k F < 3)
    {z : M} (hz : IsAlgebraic F z) (hp : E⟮z⟯ = ⊤) :
    Step E (M.restrictScalars k) := by
  have he : M = E⟮(z : Ω)⟯ := by
    have h := adjoin_map E {z} M.val
    rw [hp, Set.image_singleton] at h
    have htop : IntermediateField.map M.val ⊤ = M := by
      ext t
      constructor
      · rintro ⟨y,_,rfl⟩
        exact y.property
      · intro ht
        exact ⟨⟨t,ht⟩,trivial,rfl⟩
    rw [htop] at h
    exact h
  exact step_iff_adjoin.mpr ⟨F,hd,(z : Ω),
    hz.algHom (IsScalarTower.toAlgHom F M Ω), congrArg (restrictScalars k) he⟩

variable [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
include ρ in
theorem replace_dropping_step {B : IntermediateField k Ω}
    (hs : Step E B) (hd : ¬ B ⊓ M.restrictScalars k ≤ E) :
    Step E (M.restrictScalars k) := by
  have h := (drops_iff_step E M).mpr ⟨B,hs,hd⟩
  obtain ⟨F,hF,z,hz,hp⟩ := primitive_of_drop Ω ρ h
  exact step_of_primitive E M F hF hz hp

end Septic
