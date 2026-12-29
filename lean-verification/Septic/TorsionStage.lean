import Septic.GaloisTorsion
import Septic.LabelSymmetry

/-! Записка 49, §7. Совместное продолжение перестановки семи
пар и тождества на кручении отмеченной кубики. -/
namespace Septic
open WeierstrassCurve Affine IntermediateField Diagram Deformation
open scoped IntermediateField Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {K E B : IntermediateField k M}
    {L : IntermediateField K M} {x t : Label → M}

theorem FullStage.lift_pairs_torsion [CharZero M] [IsGalois K L] [IsGalois E M] [IsAlgClosed M]
    (s : FullStage L B) (hEB : E ≤ B) (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (hi : Function.Injective x)
    (W : WeierstrassCurve B) (ha : W.a₁ = 0) (hb : W.a₃ = 0) (g : A7) :
    ∃ σ : M ≃ₐ[B] M, (∀ i, σ (x i) = x (g • i)) ∧ (∀ i, σ (t i) = t (g • i)) ∧
      ∀ P : Points W M, TwoPrimary P → Point.map σ.toAlgHom P = P := by
  obtain ⟨π,hπ⟩ := stage_action ρ y hρ s.tower.le s.inter
  letI : Algebra.IsAlgebraic B M := ⟨fun v =>
    IsAlgebraic.tower_top_of_subalgebra_le (show E.toSubalgebra ≤ B.toSubalgebra from hEB)
      (show IsAlgebraic E v from Algebra.IsAlgebraic.isAlgebraic v)⟩
  letI : IsAlgClosure B M := ⟨inferInstance,inferInstance⟩
  letI : IsGalois B M := ⟨⟩
  letI := stage_galois L s.tower.le
  obtain ⟨σ,he,hfix⟩ := lift_torsion (stageField L B) π ha hb g
  have hs (i) : σ (x i) = x (g • i) := by
    have hh := σ.restrictNormal_commutes (stageField L B) (stageValue L B (y i))
    rw [he] at hh
    rw [← hy]
    exact hh.symm.trans (congrArg (stageField L B).val (hπ g i))
  let τ : M ≃ₐ[E] M :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun a => σ.commutes (inclusion hEB a)
  obtain ⟨e,he,ht⟩ := hc τ
  refine ⟨σ,hs,fun i => ?_,hfix⟩
  have hh : e i = g • i := hi ((he i).symm.trans (hs i))
  rw [← hh]
  exact ht i

end Septic
