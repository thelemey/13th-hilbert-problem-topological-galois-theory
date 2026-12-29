import Septic.NormalSign
import Septic.FrameTransport

/-! Записка 52. Восстановление нормальной формы над полем отношений четырёх коэффициентов и параметра d. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x y t : Label → Ω} {a b c d : Ω} {B : Quarter.Frame Ω}

theorem scale_to_coordinates (K : IntermediateField k Ω) (B : Quarter.Frame Ω)
    (h : GraphEq x y B.a B.b B.c B.e) :
    ∃ G : Quarter.Frame (coordinates K (entries B)), G.On x y := by
  let R := coordinates K (entries B)
  obtain ⟨i,hi⟩ : ∃ i, entries B i ≠ 0 := by
    by_contra! hz
    have ha : B.a = 0 := hz 0
    have hb : B.b = 0 := hz 1
    exact B.det (by rw [ha,hb,zero_mul,zero_mul,sub_zero])
  let r := entries B i
  let m (j : Fin 4) : R := ⟨_,Descent.ratio_mem K (entries B) j i⟩
  have hd : m 0 * m 3 - m 1 * m 2 ≠ 0 := by
    intro he
    have hh := congrArg R.val he
    rw [map_sub,map_mul,map_mul,map_zero] at hh
    change B.a/r * (B.e/r) - B.b/r * (B.c/r) = 0 at hh
    rw [div_mul_div_comm,div_mul_div_comm,← sub_div] at hh
    exact div_ne_zero B.det (mul_ne_zero hi hi) hh
  refine ⟨⟨m 0,m 1,m 2,m 3,hd⟩,fun j => ?_⟩
  change (B.c/r*x j+B.e/r)*y j = B.a/r*x j+B.b/r
  rw [div_mul_eq_mul_div,← add_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,h j]

theorem normalized_over {H : Quarter.Frame E} (ho : H.On x y)
    (hd : d ∈ E) (hn : d ∉ Set.range (algebraMap k Ω))
    (hv : ∀ i, 1-d*(y i)^2 ≠ 0 ∧ (1-(y i)^2)/(1-d*(y i)^2) = t i ^ 2) :
    InvolutionValues k E x (fun i => t i ^ 2) := by
  refine ⟨H.a,H.b,H.c,H.e,⟨d,hd⟩,H.det,?_,fun i => ?_⟩
  · rintro ⟨c,hc⟩
    exact hn ⟨c,congrArg E.val hc⟩
  have he := GraphEq.finite (show GraphEq x y _ _ _ _ from ho) (H.determinant Ω) i
  have hh : fractional (H.a : Ω) H.b H.c H.e (x i) = y i :=
    (div_eq_iff he).mpr ((ho i).symm.trans (mul_comm _ _))
  refine ⟨he,?_⟩
  exact hh.symm ▸ hv i

end Septic.Ninety
