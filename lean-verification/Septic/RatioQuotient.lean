import Septic.TwoRatioSteps

/-! Записка 43, §6. Деление двух нормированных семёрок даёт
сопряжённые, квадраты которых с точностью до общего множителя
совпадают с исходной дробью. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E C : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] [IsAlgClosed Ω]

omit [CharZero k] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L] in
theorem orbit_quotient {τ : A7 ≃* (stageField L C ≃ₐ[C] stageField L C)}
    {a b : Label → Ω} (ha : SquareOrbitAt L C τ a) (hb : SquareOrbitAt L C τ b)
    (hi : Function.Injective (fun i => a i / b i)) :
    SquareOrbitAt L C τ (fun i => a i / b i) := by
  obtain ⟨y,hy,_,c,hc,he⟩ := ha
  obtain ⟨z,hz,_,d,hd,hf⟩ := hb
  let w (i : Label) := y i / z i
  have hw (i : Label) : (w i : Ω)^2 = c/d*(a i/b i) := by
    change ((y i : Ω)/(z i : Ω))^2 = _
    rw [div_pow,he,hf,div_mul_div_comm]
  refine ⟨w,?_,?_,c/d,div_ne_zero hc hd,hw⟩
  · intro g i
    unfold w
    rw [map_div₀,hy,hz]
  · intro i j h
    apply hi
    apply mul_left_cancel₀ (div_ne_zero hc hd)
    exact (hw i).symm.trans (by rw [h,hw])

set_option maxHeartbeats 600000 in
theorem extract_moving [Algebra.IsAlgebraic (stageField L E) Ω]
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L) (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    (s : FullStage L E) (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hπ : PermutesSeven π (stageValue L E ∘ x)) (he : Algebra.trdeg k E = 3)
    {t : Label → stageField L E} {p q : E} (h : RadicalData k π t p q) :
    ∃ B C : IntermediateField k Ω, Step64 E B ∧ Step64 B C ∧ FullStage L B ∧ FullStage L C ∧
      ∃ τ : A7 ≃* (stageField L C ≃ₐ[C] stageField L C),
        PermutesSeven τ (stageValue L C ∘ x) ∧
        SquareOrbitAt L C τ (fun i => moving (p : Ω) (q : Ω) (t i : Ω)) := by
  obtain ⟨hr,hi,D,hd,_,ht,hp,hq,hn⟩ := h
  let M := stageField L E
  let v (z : E) (i : Label) := t i - algebraMap E M z
  have hv (z : E) : PermutesSeven π (v z) := by
    intro g i
    unfold v
    rw [map_sub,AlgEquiv.commutes,hr]
  have hj (z : E) : Function.Injective (v z) := fun _ _ h' => hi (sub_left_inj.mp h')
  have hq' : Transcendental D (algebraMap E M q) :=
    fun h' => hq (h'.tower_top _)
  obtain ⟨B,F,hB,hF,v₁,v₂,τ,hτ,ha,hb⟩ := two_ratio_steps ρ x hρ hx s π hπ he
    (hv p) (hv q) (hj p) (hj q) (shift_rank_small hd ht hp) (shift_rank_small hd ht hq') hn
  have hl := moving_injective hi (moving_distinct hq) (fun i => second_pole hq (ht i))
  refine ⟨B,F,hB,hF,v₁,v₂,τ,hτ,orbit_quotient ha hb ?_⟩
  exact M.val.injective.comp hl

end Septic
