import Septic.LabelStage
import Septic.PairFiber

/-! Записка 49, §6. Поднимаем каждую перестановку отдельно.
После разметки она сохраняет обе семёрки и относительные константы. -/
namespace Septic
open IntermediateField Diagram
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {K E B : IntermediateField k M}
    {L : IntermediateField K M} {x t : Label → M} {p q : M}

theorem pair_constants_map (hp : p ∈ B) (hq : q ∈ B) (σ : M ≃ₐ[B] M)
    (a : M) (ha : IsAlgebraic (pairBase k p q) a) :
    IsAlgebraic (pairBase k p q) (σ a) := by
  let A := k⟮p,q⟯
  have he : A ≤ B := adjoin_le_iff.mpr (by
    intro v hv
    rcases (show v = p ∨ v = q from hv) with rfl | rfl
    · exact hp
    · exact hq)
  let φ : M →ₐ[A] M := ⟨σ.toRingEquiv.toRingHom,fun b => σ.commutes (inclusion he b)⟩
  have ht : IsAlgebraic A a := IsAlgebraic.restrictScalars A
    (show IsAlgebraic (algebraicClosure A M) a from ha)
  have hh : IsAlgebraic A (φ a) := (isAlgebraic_algHom_iff φ φ.injective).mpr ht
  exact IsAlgebraic.tower_top (L := algebraicClosure A M) hh

theorem FullStage.lift_pairs [IsGalois K L] [IsGalois E M] [IsAlgClosed M]
    (s : FullStage L B) (hEB : E ≤ B) (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (hi : Function.Injective x) (g : A7) :
    ∃ σ : M ≃ₐ[B] M, (∀ i, σ (x i) = x (g • i)) ∧ ∀ i, σ (t i) = t (g • i) := by
  obtain ⟨π,hπ⟩ := stage_action ρ y hρ s.tower.le s.inter
  letI : Algebra.IsAlgebraic B M := ⟨fun v =>
    IsAlgebraic.tower_top_of_subalgebra_le (show E.toSubalgebra ≤ B.toSubalgebra from hEB)
      (show IsAlgebraic E v from Algebra.IsAlgebraic.isAlgebraic v)⟩
  letI : IsAlgClosure B M := ⟨inferInstance,inferInstance⟩
  let σ := (π g).liftNormal M
  have hs (i) : σ (x i) = x (g • i) := by
    have hh := (π g).liftNormal_commutes M (stageValue L B (y i))
    rw [← hy]
    exact hh.trans (congrArg (stageField L B).val (hπ g i))
  let τ : M ≃ₐ[E] M :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun a => σ.commutes (inclusion hEB a)
  obtain ⟨e,he,ht⟩ := hc τ
  refine ⟨σ,hs,fun i => ?_⟩
  have hh : e i = g • i := hi ((he i).symm.trans (hs i))
  rw [← hh]
  exact ht i

end Septic
