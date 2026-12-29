import Septic.RelativeIndependence

/-! Записка 49, §7. Если n независимых форм с коэффициентами
в поле постоянной кривой регулярны наверху, они добавляют n
к нижней границе рода. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M} [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M] [Fintype ι]

theorem combined_genus (ht : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hL : CurveField F L) (hu : Transcendental F u) (hl : u ∈ L)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (h : ∀ i, NoPointOver (W i) L) {X : Family W M} (hg : Generates X)
    {K : IntermediateField F M} (hK : CurveField F K) (hk : pointField X ≤ K)
    {d : Derivation F K K} {z : K} (hz : (z:M) = u) (hd : d z = 1)
    {α : Type} [Fintype α] {b : α → K} (hb : ∀ j, (b j : M) ∈ L)
    (hr : ∀ j, RegularForm d (b j)) (hi : LinearIndependent F b) :
    Fintype.card ι + Fintype.card α ≤ gapGenus F K := by
  letI := over_curve ht K hK
  obtain ⟨D,hD⟩ := extend_algebraic (M := M) d
  have hn : d ≠ 0 := by intro h0; rw [h0,Derivation.zero_apply] at hd; exact zero_ne_one hd
  have he : D u = 1 := by
    rw [← hz]
    exact (hD z).trans (by rw [hd,map_one])
  obtain ⟨Y,hY⟩ := pointField_descent hk
  let t := Sum.elim (fun i => rate d (Y i)) b
  have ht' : LinearIndependent F t := by
    apply LinearIndependent.of_comp K.val.toLinearMap
    have hh : K.val.toLinearMap ∘ t = Sum.elim (fun i => rate D (X i)) (K.val ∘ b) := by
      funext i
      rcases i with i|j
      · change K.val (rate d (Y i)) = rate D (X i)
        rw [← hY i,transport_rate hD]
      · rfl
    rw [hh]
    exact direct_independent ht hf hL hu hl he hw h hg (fun j => hb j)
      (hi.map' K.val.toLinearMap (LinearMap.ker_eq_bot.mpr K.val.injective))
  have hs (i) : RegularForm d (t i) := by
    rcases i with i|j
    · have hreg (V : WeierstrassCurve F) (p : F) (ha : p ≠ 0) (hb : p ≠ 1728)
          (he : V = model p) (T : Points V K) : RegularForm d (rate d T) := by
        subst V
        exact regular_model hK hn ha hb T
      obtain ⟨p,ha,hb,he⟩ := hw i
      exact hreg _ _ ha hb he (Y i)
    exact hr j
  simpa only [Fintype.card_sum] using hK.forms_le hn hs ht'

end Septic.ConstantCurve
