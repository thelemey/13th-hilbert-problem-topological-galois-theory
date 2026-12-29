import Septic.NinetyDiagram
import Septic.NormalSign
import Septic.FrameTransport

/-! Записка 52. Нормировка одной диаграммы на вспомогательной полной ступени над полем сжатия. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c l₀ p q r : Ω} {l : k}

variable {T : IntermediateField E Ω} [IsGalois E T] [IsGalois E Ω]
    (π : A7 ≃* (T ≃ₐ[E] T)) {X Y : Label → T} (hp : PermutesSeven π X)
    (hi : Function.Injective X)

omit [CharZero k] [IsAlgClosed k] [CharZero Ω] in
include hp hi in
theorem paired_after (s : FullStage T F) (hc : ConjugatePairs E (T.val ∘ X) t) :
    PairedAction F (T.val ∘ X) t := by
  letI := stage_galois T s.tower.le
  letI : Algebra.IsAlgebraic F Ω := ⟨fun z =>
    IsAlgebraic.tower_top_of_subalgebra_le (show E.toSubalgebra ≤ F.toSubalgebra from s.tower.le)
      (show IsAlgebraic E z from Algebra.IsAlgebraic.isAlgebraic z)⟩
  obtain ⟨τ,hτ⟩ := stage_action π X hp s.tower.le s.inter
  have hh : PairedAction F (T.val ∘ X) (T.val ∘ X) :=
    ambient_paired τ (X:=stageValue T F ∘ X) (Z:=stageValue T F ∘ X) hτ hτ
  intro g
  obtain ⟨σ,hσ,_⟩ := hh g
  let ν : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) fun a =>
    σ.commutes (inclusion s.tower.le a)
  obtain ⟨e,he,ht⟩ := hc ν
  refine ⟨σ,hσ,fun i => ?_⟩
  have eq : e i = g • i := hi (T.val.injective ((he i).symm.trans (hσ i)))
  exact (ht i).trans (congrArg t eq)

omit [CharZero k] [IsAlgClosed k] in
include hp hi in
theorem normalize (hY : PermutesSeven π Y)
    (hs : Selected k (T.val ∘ X) (T.val ∘ Y)) (hr : crossRank k (T.val ∘ Y) = 1) :
    ∃ (F : IntermediateField k Ω) (z : Label → Ω),
      FullStage T F ∧ PairedAction F (T.val ∘ X) z ∧ NormalSign F (T.val ∘ X) z ∧
      ProjectivePair (T.val ∘ Y) z := by
  obtain ⟨U,V,b,p,q,u,v,h,h₁,h₂,h₃⟩ := hs
  have s : FullStage T E := ⟨Tower.refl,inf_eq_left.mpr (base_le T)⟩
  obtain ⟨τ,_⟩ := stage_action π X hp s.tower.le s.inter
  have hc := conjugate_pairs π hp hY
  have hB := s.label_stage τ h hc
  obtain ⟨F,r,_,hf,hp',hq',hr',hn,hw⟩ := normal_sign_stage π X hp hB
    (h.matrix_over hc 0) (h.diagram 0) (smooth_diagram (h.denominators 0).1)
    h₁ h₂ h₃ hi rfl hr
  have ht := paired_after π hp hi hf hc
  refine ⟨F,_,hf,?_,hw,?_⟩
  · intro g
    obtain ⟨σ,hσ,hτ⟩ := ht g
    refine ⟨σ,hσ,fun i => ?_⟩
    have hh (a : Ω) (ha : a ∈ F) : σ a = a := σ.commutes (⟨a,ha⟩ : F)
    simp only [moving,map_mul,map_div₀,map_sub,hh r hr',hh p hp',hh q hq',hτ]
  · refine ⟨r,-(r*p),1,-q,?_,fun i => ?_⟩
    · convert mul_ne_zero hn (sub_ne_zero.mpr h₁.different) using 1
      ring
    simp only [one_mul,← sub_eq_add_neg,moving]
    have hh := h₁.denominator i
    field_simp

end Septic.Ninety
