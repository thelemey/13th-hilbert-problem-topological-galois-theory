import Septic.ModelAction

/-! Записка 44, §9. Совмещение двух базисов над полем исходной
семёрки. Перенос фиксирует все семь корней по отдельности. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [Algebra F k] [IsScalarTower F k Ω] [IsAlgClosed Ω] {v : Fin 4 → k}
    {x : Label → Ω} {p q t u f g h : Ω}

theorem section_basis (hv : IsTranscendenceBasis F v)
    (hb : AlgebraicIndependent (labelField F x) (algebraMap k Ω ∘ v))
    (ha : Algebra.trdeg (labelField F x) Ω ≤ 4)
    (ht : Transcendental (parameterModel (labelField F x) p q) t)
    (hu : Transcendental (parameterModel (labelField F x) p q)⟮t⟯ u)
    (hf : f ∈ crossField F (criticalImage p q x))
    (hg : g ∈ crossField F (criticalImage p q x))
    (hh : h ∈ crossField F (criticalImage p q x))
    (hi : AlgebraicIndependent (labelField F x) ![f,g]) :
    ∃ σ : Ω ≃ₐ[F] Ω, (∀ i, σ (x i) = x i) ∧
      ∀ a : k, IsAlgebraic F⟮t,f+t*h⟯⟮u,g+u*h⟯ (σ.symm (algebraMap k Ω a)) := by
  let A := labelField F x
  let E := parameterModel A p q
  have he (a : A) : algebraMap A Ω a ∈ E := parameterModel_mem a.property
  have hl := critical_mem F x p q
  have hj := four_parameters he (hl hf) (hl hg) (hl hh) ht hu hi
  have hd : Algebra.trdeg A Ω ≤ Cardinal.mk (Fin 4) := by simpa using ha
  obtain ⟨σ,hσ⟩ := extend_between_bases (hj.isTranscendenceBasis_of_trdeg_le_of_finite hd)
    (hb.isTranscendenceBasis_of_trdeg_le_of_finite hd)
  let μ := σ.restrictScalars F
  refine ⟨μ,fun i => σ.commutes (labelIn F x i),fun a => algebraic_four.mpr ?_⟩
  exact pullback_basis hv μ hσ a

end Septic
