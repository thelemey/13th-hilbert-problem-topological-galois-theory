import Septic.MinimalProjection

/-! Записка 49, §7. Инвариантные подгруппы
произведения групп точек и их проекции. -/
namespace Septic.Density
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist Deformation
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F}

abbrev Family (W : ι → WeierstrassCurve F) (M : Type) [Field M] [Algebra F M] :=
  (i : ι) → Points (W i) M

noncomputable abbrev singlePoint (W : ι → WeierstrassCurve F) (M : Type) [Field M] [Algebra F M]
    (i : ι) : Points (W i) M →+ Family W M :=
  axisHom (fun j => Points (W j) M) i

noncomputable def act (W : ι → WeierstrassCurve F) (σ : M →ₐ[F] M) :
    Family W M →+ Family W M where
  toFun x i := Point.map σ (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' x y := by funext i; exact map_add _ _ _

theorem act_single (σ : M →ₐ[F] M) (i : ι) (P : Points (W i) M) :
    act W σ (singlePoint W M i P) = singlePoint W M i (Point.map σ P) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [act,singlePoint,axisHom]
  · simp [act,singlePoint,axisHom,he]

structure Stable (H : AddSubgroup (Family W M)) : Prop where
  constants : ∀ i P, ¬ Moves F P → singlePoint W M i P ∈ H
  invariant : ∀ σ : M →ₐ[F] M, ∀ x ∈ H, act W σ x ∈ H

theorem Stable.project {H : AddSubgroup (Family W M)} (h : Stable H) (s : Finset ι) :
    Stable (projected H s) := by
  constructor
  · exact fun i P hp => ⟨_,h.constants i P hp,fun _ _ => rfl⟩
  rintro σ x ⟨u,hu,he⟩
  exact ⟨_,h.invariant σ u hu,fun i hi => congrArg (Point.map σ) (he i hi)⟩

variable [IsAlgClosed M] {H : AddSubgroup (Family W M)}

theorem Stable.kernel (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (h : Stable H) (hn : H ≠ ⊤) (j : ι)
    (he : ∀ x, ∃ y, x - singlePoint W M j y ∈ H) (y : Points (W j) M) :
    singlePoint W M j y ∈ H ↔ δ (W j) M y = 0 := by
  rw [variations_zero hd hf]
  refine ⟨?_,h.constants j y⟩
  intro hy hm
  apply hn
  apply top_unique
  intro x _
  obtain ⟨z,hz⟩ := he x
  have hh : singlePoint W M j z ∈ H := by
    by_cases ht : Moves F z
    · obtain ⟨σ,rfl⟩ := point_conjugacy hd hm ht
      rw [← act_single]
      exact h.invariant σ _ hy
    exact h.constants j z ht
  simpa using H.add_mem hz hh

end Septic.Density
