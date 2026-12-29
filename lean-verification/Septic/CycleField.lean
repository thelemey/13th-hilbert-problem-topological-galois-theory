import Septic.KernelPush

/-! Записка 49, §7. Спуск конечного цикла в конечнопорождённое подполе. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist

noncomputable def extendCycles (C : Type) [Field C] [Algebra F C] (j : N →ₐ[F] M) :
    Cycles F C N →+ Cycles F C M :=
  FreeAbelianGroup.map (fun σ => j.comp σ)

theorem extend_injective (j : N →ₐ[F] M) :
    Function.Injective (extendCycles C j) := by
  let f := fun σ : C →ₐ[F] N => j.comp σ
  have hf : Function.Injective f := fun σ τ he =>
    AlgHom.ext fun x => j.injective (congrArg (fun u : C →ₐ[F] M => u x) he)
  let r := FreeAbelianGroup.lift (fun τ : C →ₐ[F] M =>
    if h : ∃ σ, f σ = τ then FreeAbelianGroup.of h.choose else 0)
  have he : r.comp (extendCycles C j) = AddMonoidHom.id _ := by
    apply FreeAbelianGroup.lift_ext
    intro σ
    rw [AddMonoidHom.comp_apply,extendCycles,FreeAbelianGroup.map_of_apply]
    have hu : ∃ t, f t = j.comp σ := ⟨σ,rfl⟩
    unfold r
    rw [FreeAbelianGroup.lift_apply_of,dif_pos hu,show hu.choose = σ from hf hu.choose_spec]
    rfl
  exact Function.LeftInverse.injective (g := r) fun z => DFunLike.congr_fun he z

theorem finite_image (hC : CurveField F C) (σ : C →ₐ[F] M) :
    ∃ D : IntermediateField F M, D.FG ∧ ∀ x, σ x ∈ D := by
  obtain ⟨s,hs,he⟩ := fg_def.mp hC.fg
  refine ⟨adjoin F (σ '' s),fg_adjoin_of_finite (hs.image _),?_⟩
  rw [← adjoin_map,he]
  intro x
  exact ⟨x,trivial,rfl⟩

theorem cycle_field (hC : CurveField F C) (z : Cycles F C M) :
    ∃ D : IntermediateField F M, D.FG ∧ ∀ T : IntermediateField F M, D ≤ T →
      ∃ u : Cycles F C T, extendCycles C T.val u = z := by
  refine FreeAbelianGroup.induction_on z ?_ ?_ ?_ ?_
  · exact ⟨⊥,fg_bot,fun _ _ => ⟨0,map_zero _⟩⟩
  · intro σ
    obtain ⟨D,hD,hs⟩ := finite_image hC σ
    refine ⟨D,hD,?_⟩
    intro T ht
    let τ := σ.codRestrict T.toSubalgebra (fun x => ht (hs x))
    refine ⟨FreeAbelianGroup.of τ,?_⟩
    rw [extendCycles,FreeAbelianGroup.map_of_apply]
    rfl
  · rintro σ ⟨D,hD,h⟩
    refine ⟨D,hD,?_⟩
    intro T ht
    obtain ⟨u,hu⟩ := h T ht
    exact ⟨-u,by rw [map_neg,hu]⟩
  rintro a b ⟨D,hD,ha⟩ ⟨E,hE,hb⟩
  refine ⟨D ⊔ E,fg_sup hD hE,?_⟩
  intro T ht
  obtain ⟨u,hu⟩ := ha T (le_sup_left.trans ht)
  obtain ⟨v,hv⟩ := hb T (le_sup_right.trans ht)
  exact ⟨u+v,by rw [map_add,hu,hv]⟩

end Septic.Pic
