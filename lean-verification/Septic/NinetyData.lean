import Septic.NinetyScale
import Septic.TraceRight
import Septic.FixedFrameParameter

/-! Записка 52. Перенос нормальной формы из вспомогательного поля в точное поле данных K(B). -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x y t : Label → Ω} {a b c d : Ω} {B : Quarter.Frame Ω}

theorem normal_data [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [CharZero Ω]
    (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ K) (hf : K ≤ F)
    (ha : PairedAction F x t) (h : NormalSign F x t) :
    ∃ (B : Quarter.Frame Ω) (y : Label → Ω) (d : Ω),
      coordinates K (entries B) ≤ F ∧ d ∈ coordinates K (entries B) ∧
      GraphEq x y B.a B.b B.c B.e ∧ RightChoice k (Descent.squared y) t d 1 ∧
      Function.Injective (Descent.squared y) ∧ 3 ≤ crossRank k (Descent.squared y) ∧
      NormalSign (coordinates K (entries B)) x t := by
  obtain ⟨u,v,r,s,δ,hb,hn,hv⟩ := h.values
  let G : Quarter.Frame F := ⟨u,v,r,s,hb⟩
  let B := ambientFrame G
  let y := fractional B.a B.b B.c B.e ∘ x
  let d := δ.val
  have he : GraphEq x y B.a B.b B.c B.e := fun i => mul_div_cancel₀ _ (hv i).1
  have hd : d ∉ Set.range (algebraMap k Ω) := by
    rintro ⟨z,hz⟩
    exact hn ⟨z,Subtype.ext hz⟩
  have hd' : d ≠ 1 := fun hh => hd ⟨1,(map_one _).trans hh.symm⟩
  have hr : Septic.Realizes k t := by
    intro g
    obtain ⟨σ,_,hσ⟩ := ha.joint g
    exact ⟨σ,hσ⟩
  have hi : Function.Injective t := fun _ _ ht => h.distinct (congrArg (· ^ 2) ht)
  have hy (i) : (1-d*Descent.squared y i)*t i^2 = 1-Descent.squared y i := by
    have hh : (1-Descent.squared y i)/(1-d*Descent.squared y i) = t i ^ 2 := (hv i).2.2
    rw [← hh]
    exact mul_div_cancel₀ _ (hv i).2.1
  obtain ⟨hw,hi',hr'⟩ := right_of_square (free_cross hr hi) h.one one_ne_zero hd'
    h.distinct h.three.ge (fun i => (one_mul _).symm) hy
  have hm := fixed_frame_parameter (B:=B) hx hk he hw hi' hr'
  obtain ⟨H,ho⟩ := scale_to_coordinates K B he
  exact ⟨B,y,d,ambient_frame_le G hf,hm,he,hw,hi',hr',
    normalized_over ho hm hd (fun i => (hv i).2),h.distinct,h.one,h.three,h.full⟩

end Septic.Ninety
