import Septic.InvolutionStage
import Septic.AmbientSign

/-! Записка 48, §3. Формула (4) на полном этапе. Последнее
извлечение квадратного корня нормирует правую стрелку без
остаточного скалярного множителя. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω} {x t : Label → Ω}
    {p q u v : Ω} {A : Form Ω}

omit [CharZero Ω] in
theorem InvolutionValues.mono {z : Label → Ω}
    (h : InvolutionValues k E x z) (hl : E ≤ F) : InvolutionValues k F x z := by
  obtain ⟨a,b,c,e,d,hn,hd,hv⟩ := h
  let j := inclusion hl
  refine ⟨j a,j b,j c,j e,j d,?_,?_,hv⟩
  · rw [← map_mul,← map_mul,← map_sub]
    exact (map_ne_zero_iff j j.injective).mpr hn
  · rintro ⟨w,hw⟩
    exact hd ⟨w,j.injective ((j.commutes w).trans hw)⟩

structure NormalSign (E : IntermediateField k Ω) (x T : Label → Ω) : Prop where
  values : InvolutionValues k E x (fun i => T i ^ 2)
  distinct : Function.Injective (fun i => T i ^ 2)
  one : crossRank k T = 1
  three : crossRank k (fun i => T i ^ 2) = 3
  full : FullLog k (fun i => T i ^ 2)

omit [CharZero Ω] in
theorem StrongArrows.normal {c : Ω} (h : StrongArrows k x t A p q)
    (ht : crossRank k t = 1) (hc : c ≠ 0)
    (hi : InvolutionValues k E x (fun i => c^2 * criticalImage p q t i)) :
    NormalSign E x (fun i => c * moving p q (t i)) := by
  have hn (i) : criticalImage p q t i ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (h.numerator i) (h.denominator i))
  have hs := pow_ne_zero 2 hc
  have he : (fun i => (c*moving p q (t i))^2) =
      (fun i => c^2 * criticalImage p q t i) := funext fun i => mul_pow _ _ _
  constructor
  · rw [he];exact hi
  · rw [he];exact fun _ _ e => h.distinct (mul_left_cancel₀ hs e)
  · exact (crossRank_scale hc (moving p q ∘ t)).trans
      ((moving_rank k (sub_ne_zero.mpr h.different) h.denominator).trans ht)
  · rw [he,crossRank_scale hs,h.rank]
  · rw [he,FullLog,logSpan_scale k hs hn,timesSpan_scale _ hs]
    exact h.full

variable [IsAlgClosed Ω] [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L)
    (hρ : PermutesSeven ρ y)

include hρ in
theorem normal_sign_stage (f : FullStage L E) (hm : ∀ i j, A i j ∈ E)
    (ha : DiagramAt x t A) (hs : SmoothDiagram A) (h : StrongArrows k x t A p q)
    (hd : CriticalPairData (chart (transpose A)) u v) (hu : u ≠ v)
    (hx : Function.Injective y) (he : L.val ∘ y = x) (ht : crossRank k t = 1) :
    ∃ (F : IntermediateField k Ω) (c : Ω), E ≤ F ∧ FullStage L F ∧
      p ∈ F ∧ q ∈ F ∧ c ∈ F ∧ c ≠ 0 ∧ NormalSign F x (fun i => c*moving p q (t i)) := by
  obtain ⟨B,s,d,hf,hb,hp,hq,hu',hv',hs',hd',hw⟩ :=
    enlarge_square ρ y hρ f hm ha hs h.critical h.different hd hu
  have ho (i) : x i ∉ B := by
    rw [← he]
    exact fun hi => label_outside ρ y hρ hx i
      (hf.inter.le (show (y i : Ω) ∈ B ⊓ L.restrictScalars k from ⟨hi,(y i).property⟩))
  obtain ⟨l,hl,hn,hi⟩ := hw.involution ha h.critical h.different h.j h.left hu' hv' hs' hd' ho
  have hm' (i j) := hb (hm i j)
  have hl' : l ∈ B := by
    rw [hl]
    exact B.div_mem (left_at_mem hm' hq hu') (left_at_mem hm' hp hu')
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq l (by decide : 0 < 2)
  obtain ⟨F,ht',hf',hc'⟩ := enlarge_quadratic ρ y hρ hf (p := c)
    B.zero_mem (B.neg_mem hl') (by rw [hc,zero_mul,add_zero,add_neg_cancel])
  have hn' : c ≠ 0 := by intro hz;apply hn;rw [← hc,hz];norm_num
  refine ⟨F,c,hb.trans ht',hf',ht' hp,ht' hq,hc',hn',h.normal ht hn' ?_⟩
  rw [hc]
  exact hi.mono ht'

end Septic
