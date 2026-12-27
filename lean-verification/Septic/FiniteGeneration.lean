import Septic.SurfaceBase

/-! Записка 39. Конечная порождённость этапов и выбор одной
трансцендентной переменной для общего слоя. -/
namespace Septic
open IntermediateField Cardinal
open scoped IntermediateField

variable {k E Ω : Type} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra k E]
    {K B : IntermediateField k Ω}

theorem Tower.fg (ht : Tower K B) (hf : K.FG) : B.FG := by
  induction ht with
  | refl => exact hf
  | snoc _ h ih =>
    obtain ⟨_,_,_,x,_,rfl⟩ := h
    exact fg_sup ih (fg_adjoin_of_finite (Set.finite_singleton x))

theorem top_fg (h : B.FG) : (⊤ : IntermediateField k B).FG := by
  obtain ⟨s,hs,he⟩ := fg_def.mp h
  have hh : s ⊆ (B : Set Ω) := he ▸ subset_adjoin k s
  rw [fg_def]
  refine ⟨Subtype.val ⁻¹' s,hs.preimage Subtype.val_injective.injOn,?_⟩
  apply lift_injective B
  rw [lift_adjoin,lift_top,Set.image_preimage_eq_of_subset]
  · exact he
  · intro x hx
    exact ⟨⟨x,hh hx⟩,rfl⟩

theorem fg_over (C : IntermediateField k E)
    (h : (⊤ : IntermediateField k E).FG) : (⊤ : IntermediateField C E).FG := by
  obtain ⟨s,hs,he⟩ := fg_def.mp h
  rw [fg_def]
  refine ⟨s,hs,?_⟩
  have hh := restrictScalars_adjoin_eq_sup k C s
  rw [he,sup_top_eq] at hh
  exact eq_top_iff.mpr (fun x _ => show x ∈ (adjoin C s).restrictScalars k by
    rw [hh]; trivial)

theorem one_variable (C : IntermediateField k E)
    (h : (⊤ : IntermediateField k E).FG) (ht : Algebra.trdeg k E = 3)
    (hc : Algebra.trdeg k C = 2) :
    ∃ x : E, Transcendental C x ∧ FiniteDimensional C⟮x⟯ E := by
  haveI : Algebra.Transcendental C E := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have he := trdeg_add_eq k C (A := E)
    rw [trdeg_eq_zero (R := C),add_zero,hc,ht] at he
    norm_num at he
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R := C) (A := E)
  refine ⟨x,hx,?_⟩
  let D := C⟮x⟯.restrictScalars k
  haveI : FaithfulSMul C C⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective C C⟮x⟯).mpr (algebraMap C C⟮x⟯).injective
  have hd : Algebra.trdeg k D = 3 := by
    have he := trdeg_add_eq k C (A := C⟮x⟯)
    rw [hc,trdeg_singleton hx] at he
    exact he.symm.trans (by norm_num)
  haveI : Algebra.IsAlgebraic D E := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have he := add_le_add (le_refl (Algebra.trdeg k D)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq,ht,hd] at he
    norm_num at he
  have hf : FiniteDimensional D E := finite_of_fg_of_isAlgebraic (fg_over D h)
  exact hf

end Septic
