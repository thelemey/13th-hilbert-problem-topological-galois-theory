import Septic.CriticalStage
import Septic.InvolutionValues
import Septic.SquareValues

/-! Записка 48. Над полным этапом приводим левую стрелку к
инволюции от квадрата. Параметр d непостоянен по формуле для j. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω} {x t : Label → Ω}
    {p q u v s d : Ω} {A : Form Ω}

theorem Diagram.SquareCoordinates.involution
    (h : SquareCoordinates (leftCoeffs A p) (leftCoeffs A q) u v s d)
    (ha : DiagramAt x t A) (hc : CriticalPairData (chart A) p q) (hp : p ≠ q)
    (hj : Transcendental k (jInvariant (branchQuartic A)))
    (hl : FractionValues (arrowFactor A p) (arrowFactor A q) x (criticalImage p q t))
    (hu : u ∈ E) (hv : v ∈ E) (hs : s ∈ E) (hd : d ∈ E) (hx : ∀ i, x i ∉ E) :
    ∃ l : Ω, l = quad (leftCoeffs A q) u / quad (leftCoeffs A p) u ∧ l ≠ 0 ∧ InvolutionValues k E x (fun i => l*criticalImage p q t i) := by
  obtain ⟨r,hr,he⟩ := ha.discriminant_product hc hp
  rw [h.j hr he] at hj
  refine ⟨_,rfl,div_ne_zero h.c h.a,⟨s,hs⟩,⟨-s*u,E.mul_mem (E.neg_mem hs) hu⟩,
    ⟨1,E.one_mem⟩,⟨-v,E.neg_mem hv⟩,⟨d,hd⟩,?_,?_,fun i => ?_⟩
  · exact fun hz => h.det (congrArg E.val hz)
  · rintro ⟨b,hb⟩
    exact even_nonconstant hj ⟨b,congrArg E.val hb⟩
  · apply h.values (w := x i) (z := criticalImage p q t i) (fun e => hx i (e.symm ▸ hv))
    · rw [eval_left];exact hl.1 i
    · rw [eval_left,eval_left];exact hl.2 i

variable [IsAlgClosed Ω] [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L)
    (hρ : PermutesSeven ρ y)

include hρ in
theorem enlarge_square (f : FullStage L E) (hm : ∀ i j, A i j ∈ E)
    (ha : DiagramAt x t A) (hs : SmoothDiagram A)
    (hc : CriticalPairData (chart A) p q) (hp : p ≠ q)
    (hd : CriticalPairData (chart (transpose A)) u v) (hu : u ≠ v) :
    ∃ (F : IntermediateField k Ω) (s d : Ω), FullStage L F ∧ E ≤ F ∧ p ∈ F ∧ q ∈ F ∧ u ∈ F ∧ v ∈ F ∧
      s ∈ F ∧ d ∈ F ∧ SquareCoordinates (leftCoeffs A p) (leftCoeffs A q) u v s d := by
  obtain ⟨B,hb,hf,hp',hq',hu',hv'⟩ := enlarge_both ρ y hρ f hm hc hd
  have hm' (i j) := hb (hm i j)
  have h1 := left_at_mem hm' hp' hu'
  have h2 := left_at_mem hm' hp' hv'
  have h3 := left_at_mem hm' hq' hu'
  have h4 := left_at_mem hm' hq' hv'
  have hr := B.div_mem (B.neg_mem h2) h1
  obtain ⟨s,he⟩ := IsAlgClosed.exists_pow_nat_eq
    (-quad (leftCoeffs A p) v / quad (leftCoeffs A p) u) (by decide : 0 < 2)
  obtain ⟨F,hl,hf',hs'⟩ := enlarge_quadratic ρ y hρ hf (p := s)
    B.zero_mem (B.neg_mem hr) (by rw [he,zero_mul,add_zero,add_neg_cancel])
  exact ⟨F,s,_,hf',hb.trans hl,hl hp',hl hq',hl hu',hl hv',hs',hl (B.div_mem (B.mul_mem h1 h4) (B.mul_mem h2 h3)),
    square_coordinates ha hs hc hp hd hu he⟩

end Septic
