import Septic.MonodromyFixed
import Septic.MonodromyClosure
import Septic.CurveChoice
import Septic.MonodromyOperator

/-! Записка 53. Относительное алгебраическое замыкание поля кривой в конечно порождённом надполе. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))

variable {ρ σ}

abbrev hull (C : IntermediateField k X) :=
  (algebraicClosure C X).restrictScalars k

theorem le_hull (C : IntermediateField k X) : C ≤ hull C := by
  intro x hx
  exact (algebraicClosure C X).algebraMap_mem (⟨x,hx⟩ : C)

theorem hull_map (τ : X ≃ₐ[k] X) {B : IntermediateField k X}
    (ht : ∀ x ∈ C, τ x ∈ B) {a : X} (ha : a ∈ hull C) : τ a ∈ hull B := by
  let f : C →ₐ[k] B := (τ.toAlgHom.comp C.val).codRestrict B.toSubalgebra (fun x =>
    ht x.val x.property)
  have he : IsAlgebraic C a := mem_algebraicClosure_iff.mp ha
  have hh : IsAlgebraic B (τ a) :=
    he.ringHom_of_comp_eq f.toRingHom τ.toAlgHom.toRingHom f.injective (by ext;rfl)
  exact mem_algebraicClosure_iff.mpr hh

theorem FaithfulCurve.hull_curve (h : FaithfulCurve ρ C)
    (hf : (⊤ : IntermediateField k X).FG) : FaithfulCurve ρ (hull C) := by
  refine ⟨⟨top_fg (subfield_fg hf _),?_⟩,
    fun g _ hx => hull_map _ (h.stable g) hx,fun g hg => ?_⟩
  · exact (Curve.closure_dimension k (C:=C) (E:=X)).trans h.curve.trdeg
  · exact h.faithful g (fun x hx => hg x (le_hull C hx))

theorem closure_val (C : IntermediateField k X) : closedImage C.val = hull C := by
  change hull C.val.fieldRange = hull C
  rw [fieldRange_val]

theorem stable_of_closed (τ : X ≃ₐ[k] X)
    (he : closedImage C.val = closedImage (τ.toAlgHom.comp C.val)) :
    ∀ x ∈ hull C, τ x ∈ hull C := by
  intro x hx
  rw [closure_val] at he
  rw [he]
  exact hull_map (B:=(τ.toAlgHom.comp C.val).fieldRange) τ (fun y hy => ⟨⟨y,hy⟩,rfl⟩) hx

end Septic.Monodromy

/-! Записка 53. Подгруппы поточечной и множественной стабилизации. Два разных способа спуска. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))

def preserves (C : IntermediateField k X) : Subgroup Γ where
  carrier := {g | ∀ x ∈ C, σ g x ∈ C}
  one_mem' := fun x hx => by rw [map_one];exact hx
  mul_mem' := fun {g r} hg hr x hx => by
    rw [map_mul,AlgEquiv.mul_apply]
    exact hg _ (hr x hx)
  inv_mem' := by
    intro g hg
    have hh : ∀ n : ℕ, ∀ x ∈ C, σ (g^n) x ∈ C := by
      intro n
      induction n with
      | zero => intro x hx;rw [pow_zero,map_one];exact hx
      | succ n ih =>
        intro x hx
        rw [pow_succ',map_mul,AlgEquiv.mul_apply]
        exact hg _ (ih _ hx)
    have he : g⁻¹ = g^(orderOf g-1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ',Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]
    rw [he]
    exact hh _

def fixes (C : IntermediateField k X) : Subgroup Γ where
  carrier := {g | ∀ x ∈ C, σ g x = x}
  one_mem' := fun x _ => by rw [map_one];rfl
  mul_mem' := fun {g r} hg hr x hx => by rw [map_mul,AlgEquiv.mul_apply,hr x hx,hg x hx]
  inv_mem' := fun {g} hg x hx => by
    apply (σ g).injective
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,hg x hx]
    rfl

theorem fixes_preserves : fixes σ C ≤ preserves σ (hull C) := by
  intro g hg x hx
  exact hull_map (σ g) (fun y hy => (show σ g y = y from hg y hy).symm ▸ hy) hx

def below (σ : Γ →* (X ≃ₐ[k] X)) (H : Subgroup Γ) : IntermediateField k X :=
  fixedField (H.map σ)

omit [Finite Γ] in
theorem le_below {H : Subgroup Γ} : C ≤ below σ H ↔ H ≤ fixes σ C := by
  constructor
  · intro h g hg x hx
    exact (mem_fixedField_iff _ _).mp (h hx) _ ⟨g,hg,rfl⟩
  · intro h x hx
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨g,hg,rfl⟩
    exact h hg _ hx

end Septic.Monodromy

/-! Записка 53. Два поля спуска над нормальным накрытием. Тот же образ и образ после замены кривой. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))

omit [Finite Γ] in
theorem below_sup (H J : Subgroup Γ) : below σ (H ⊔ J) = below σ H ⊓ below σ J := by
  apply le_antisymm
  · have hh := (le_below σ (H:=H ⊔ J)).mp (le_refl _)
    exact le_inf ((le_below σ).mpr (le_sup_left.trans hh))
      ((le_below σ).mpr (le_sup_right.trans hh))
  exact (le_below σ).mpr (sup_le ((le_below σ).mp inf_le_left) ((le_below σ).mp inf_le_right))

theorem below_curve (J : Subgroup Γ) (h : FaithfulCurve ρ C)
    (hj : J ≤ preserves σ C) (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) :
    FaithfulCurve ρ (C ⊓ below σ J) := by
  let τ := σ.comp J.subtype
  have he : J.map σ = τ.range := by
    ext x
    exact ⟨fun ⟨r,hr,hx⟩ => ⟨⟨r,hr⟩,hx⟩,fun ⟨r,hx⟩ => ⟨r.val,r.property,hx⟩⟩
  rw [below,he]
  exact h.fixed (σ:=τ) (fun r => hj r.property) (fun g r x => hc g r.val x)

variable {r : Γ → ℕ} {n : ℕ} {J : Subgroup Γ}

omit [Finite Γ] in
theorem same_field (hj : C ≤ below σ J)
    (hr : ∀ g, r g < n → ∀ x ∈ C, σ g x = x) : C ≤ below σ J ⊓ below σ (low r n) :=
  le_inf hj ((le_below σ).mpr (low_le.mpr hr))

theorem change_curve (h : FaithfulCurve ρ C) (hf : (⊤ : IntermediateField k X).FG)
    (hj : C ≤ below σ J) (hc : ∀ g t x, ρ g (σ t x) = σ t (ρ g x))
    (hr : ∀ g, r g < n → closedImage C.val = closedImage ((σ g).toAlgHom.comp C.val)) :
    ∃ B, FaithfulCurve ρ B ∧ B ≤ below σ J ⊓ below σ (low r n) := by
  have h₁ : J ≤ preserves σ (hull C) :=
    ((le_below σ).mp hj).trans (fixes_preserves σ)
  have h₂ : low r n ≤ preserves σ (hull C) :=
    low_le.mpr (fun g hg => stable_of_closed _ (hr g hg))
  rw [← below_sup]
  exact ⟨_,below_curve ρ σ _ (h.hull_curve hf) (sup_le h₁ h₂) hc,inf_le_right⟩

end Septic.Monodromy
