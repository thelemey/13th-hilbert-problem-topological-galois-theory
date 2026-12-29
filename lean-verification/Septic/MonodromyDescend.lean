import Septic.MonodromyEqualCurve
import Septic.MonodromyReflect

/-! Записка 53. Одновременный спуск всех общих регулярных дифференциалов на кривую совпадения. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
variable [CharZero k] [CharZero M] [CharZero X] [IsAlgClosed k]
    {ι : Type} {f : ι → M}

theorem descend (h : CurveField k M) (hc : CurveField k (agreement u v)) (hd : d s ≠ 0) :
    ∃ (δ : Derivation k (agreement u v) (agreement u v)) (c : M), δ ≠ 0 ∧ c ≠ 0 ∧
      ∀ a : M, RegularForm d a → pull d u s a = pull d v s a →
        ∃ b : agreement u v, b.val = c*a ∧ RegularForm δ b := by
  let E := agreement u v
  obtain ⟨δ,hδ⟩ := hc.derivation
  obtain ⟨t,ht,ht'⟩ := moving_transcendental hδ
  obtain ⟨D,he⟩ := ConstantCurve.extend_curve_derivation hc h E.val δ
  have ha : D (E.val t) ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ E.val.injective).mpr ht'
  have hD : D ≠ 0 := fun hh => ha (by rw [hh];rfl)
  have hd' : d ≠ 0 := fun hh => hd (by rw [hh];rfl)
  obtain ⟨c,hc',hcd⟩ := h.derivation_ratio hd' hD
  have hx : Transcendental k (E.val t) := fun hh =>
    ht ((isAlgebraic_algHom_iff E.val E.val.injective).mp hh)
  have ht'' := h.derivative_ne hd' hx
  refine ⟨δ,c,hδ,hc',fun a hr hp => ?_⟩
  rw [pull_change h u hd ht'',pull_change h v hd ht''] at hp
  have hb : a / d (E.val t) ∈ E := coefficient_mem hx t.property hp
  have hm : c*a ∈ E := by
    have hh : D (E.val t) ∈ E := by rw [he];exact (δ t).property
    have hn := E.mul_mem hh hb
    rw [hcd,Derivation.smul_apply,smul_eq_mul,mul_assoc,mul_div_cancel₀ _ ht''] at hn
    exact hn
  refine ⟨⟨c*a,hm⟩,rfl,reflect_regular hc h hδ hD he ?_⟩
  intro w hw
  change w (c*a) ≤ w (D (localParameter w))
  rw [hcd,Derivation.smul_apply,smul_eq_mul,map_mul,map_mul]
  exact mul_le_mul_of_nonneg_left (hr w hw) zero_le'

theorem descend_rank [Fintype ι] (h : CurveField k M) (hc : CurveField k (agreement u v))
    (hd : d s ≠ 0) (hi : LinearIndependent k f) (hr : ∀ i, RegularForm d (f i))
    (he : ∀ i, pull d u s (f i) = pull d v s (f i)) :
    Fintype.card ι ≤ gapGenus k (agreement u v) := by
  obtain ⟨δ,c,hδ,hn,hc'⟩ := descend h hc hd
  choose b hb hb' using fun i => hc' (f i) (hr i) (he i)
  apply hc.forms_le hδ hb'
  apply LinearIndependent.of_comp (agreement u v).val.toLinearMap
  have hf : (agreement u v).val.toLinearMap ∘ b = (LinearMap.mulLeft k c) ∘ f :=
    funext hb
  rw [hf]
  exact hi.map' _ (LinearMap.ker_eq_bot.mpr (fun _ _ h => mul_left_cancel₀ hn h))

end Septic.Monodromy
