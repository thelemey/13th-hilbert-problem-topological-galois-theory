import Septic.CubicTower
import Septic.BasePresentation
import Septic.ThreeDiagrams
import Septic.CubicExample

/-! Записка 47. Сопряжённость пар следует из полного действия
на этапе. Поле всех трёх меток по-прежнему даёт полный этап. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {L : IntermediateField K Ω} {x t : Label → Ω} {U W : Form Ω} {z : Row Ω}

theorem conjugate_pairs {D : IntermediateField E Ω} [Normal E D]
    (π : A7 ≃* (D ≃ₐ[E] D)) {y u : Label → D} (hy : PermutesSeven π y)
    (hu : PermutesSeven π u) : ConjugatePairs E (D.val ∘ y) (D.val ∘ u) := by
  intro σ
  obtain ⟨g,he⟩ := π.surjective (σ.restrictNormal D)
  refine ⟨g.val,fun i => ?_,fun i => ?_⟩
  · have hm := σ.restrictNormal_commutes D (y i)
    rw [← he,hy] at hm
    exact hm.symm
  · have hm := σ.restrictNormal_commutes D (u i)
    rw [← he,hu] at hm
    exact hm.symm

theorem FullStage.label_stage [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L] [IsGalois E Ω]
    (s : FullStage L E) (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (h : RegularPencil x t U W z) (hc : ConjugatePairs E x t) :
    FullStage L ((adjoin E (Set.range z)).restrictScalars k) := by
  let B := adjoin E (Set.range z)
  haveI := stage_galois L s.tower.le
  obtain ⟨hd,_,hb,_⟩ := h.label_order hc
  have hi := small_meet _ B π (lt_of_le_of_lt hb (by decide))
  have hs := (h.over_base hc).tower h.distinct
  refine ⟨s.tower.trans hs,le_antisymm ?_
    (le_inf (s.tower.le.trans hs.le) (base_le L))⟩
  intro v hv
  have hm : v ∈ B ⊓ stageField L E :=
    ⟨hv.1,subset_adjoin E (L : Set Ω) hv.2⟩
  rw [hi] at hm
  obtain ⟨w,rfl⟩ := mem_bot.mp hm
  exact s.inter.le (show algebraMap E Ω w ∈ E ⊓ L.restrictScalars k from ⟨w.property,hv.2⟩)

theorem oriented_stage_galois [CharZero Ω] [IsAlgClosed Ω] {a b c : Ω}
    (hi : AlgebraicIndependent k ![a,b,c]) (ht : Algebra.trdeg k Ω = 3)
    (he : orientedBase k a b c x ≤ E) : IsGalois E Ω := by
  letI := oriented_algebraic hi ht x
  haveI : Algebra.IsAlgebraic E Ω := ⟨fun v =>
    IsAlgebraic.tower_top_of_subalgebra_le (show (orientedBase k a b c x).toSubalgebra ≤
      E.toSubalgebra from he) (Algebra.IsAlgebraic.isAlgebraic v)⟩
  letI : IsAlgClosure E Ω := ⟨inferInstance,inferInstance⟩
  exact ⟨⟩

end Septic
