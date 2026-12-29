import Septic.NormalSign
import Septic.SevenTrace

/-! Записка 52. Следовой нуль над точным полем данных. Координаты порождающего прямой U пропорциональны выбранной правой семёрке. -/
namespace Septic.Ninety
open IntermediateField Module Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x t : Label → Ω}

def TraceZero (E : IntermediateField k Ω) (x t : Label → Ω) : Prop :=
  ∃ (A : Type) (_ : Field A) (_ : Algebra E A) (_ : Algebra k A) (_ : IsScalarTower k E A)
    (_ : FiniteDimensional E A) (σ : Label ↪ (A →ₐ[E] Ω)) (u z h : A),
    finrank E A = 7 ∧ slots σ u = x ∧ E⟮u⟯ = ⊤ ∧ InvolutionForm k E u z ∧
    SignCondition k σ z ∧ slots σ z = (fun i => (t i)^2) ∧
    finrank E (elementU k E z) = 1 ∧ h ∈ elementU k E z ∧ h ≠ 0 ∧
    7*(h^2/z)-algebraMap E A (Algebra.trace E A (h^2/z)) = 0 ∧
    ∃ c : Ω, c ≠ 0 ∧ c • slots σ h = t

theorem zero_line [Algebra.IsAlgebraic E Ω] (ht : Algebra.trdeg k E = 3)
    {A : Type} [Field A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [FiniteDimensional E A] (σ : Label ↪ (A →ₐ[E] Ω)) (hd : finrank E A = 7)
    {u : A} (hu : slots σ u = x) (hg : E⟮u⟯ = ⊤) (h : NormalSign E x t) : TraceZero E x t := by
  obtain ⟨z,hz,hz'⟩ := h.values.lift σ hu
  have hn : z ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : Label) ≠ 1) (h.distinct (by rw [← hz'];simp [slots]))
  have hi := h.distinct
  have hr := h.three
  have hf := h.full
  rw [← hz'] at hi hr hf
  have he (i) : t i ^ 2 = 1 * slots σ z i := by rw [hz',one_mul]
  have hw := sign_condition_of_root σ hd ht hn hi hr hf one_ne_zero he h.one
  have hU := (element_dimensions σ hd hn ht hi hr).2.mpr hw.2.2.2.1
  letI : Nontrivial (elementU k E z) := nontrivial_of_finrank_pos
    (show 0 < finrank E (elementU k E z) by rw [hU]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : elementU k E z)
  have hv' : (v : A) ≠ 0 := fun h => hv (Subtype.ext h)
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap E A).injective
  have hI := (seven_trace_iff hd (v.val^2/z)).mp (hw.2.2.2.2 v v.property hv')
  have hm := (rank_one_iff_split_U σ hd hn ht hi hr one_ne_zero he).mp h.one
  obtain ⟨c,hc⟩ := line_multiple ((splitSpan_rank σ hd _).trans hU) (slots_mem σ v.property)
    (show slots σ v.val ≠ 0 from fun e => slots_nonzero σ hv' 0 (congrFun e 0)) hm
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,σ,u,z,v,
    hd,hu,hg,hz,hw,hz',hU,v.property,hv',hI,c,?_,hc⟩
  intro he'
  rw [he',zero_smul] at hc
  apply slots_nonzero σ hn 0
  rw [hz',← hc]
  simp

end Septic.Ninety
