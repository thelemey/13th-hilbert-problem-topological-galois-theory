import Septic.NormChoice
import Septic.AlignedSigns

/-! Записка 48. Согласованная система после деления на норму
имеет тот же ранг квадратов. Связь с любым набором корней. -/
namespace Septic
variable {k E M A Ω : Type} [Field k] [Field E] [Field M] [Field A] [Field Ω]
    [Algebra k M] [Algebra k Ω] [Algebra E A] [Algebra E M] [Algebra M Ω]
    [IsScalarTower k M Ω] (σ : Label ↪ (A →ₐ[E] M)) {z h : A}
    (hz : z ≠ 0) (hi : Function.Injective (slots σ z)) (hr : crossRank k (slots σ z) = 3)
    (ht : Algebra.trdeg k M = 3)

include hz hi hr ht

theorem high_of_root {v : Label → Ω} [Algebra.IsAlgebraic M Ω]
    (he : ∀ i, v i^2 = algebraMap M Ω (slots σ z i)) : HighSquare k v := by
  let j := IsScalarTower.toAlgHom k M Ω
  have hf : (fun i => v i^2) = j ∘ slots σ z := funext he
  refine ⟨trdeg_algebraic_three ht,fun i hn => ?_,hf.symm ▸ j.injective.comp hi,
    hf.symm ▸ ((crossRank_map j _).trans hr)⟩
  exact (map_ne_zero_iff _ j.injective).mpr (slots_nonzero σ hz i)
    (by change algebraMap M Ω _ = _;rw [← he,hn];norm_num)

theorem norm_slots [FiniteDimensional E A] (hh : h^2 = normRatio E z) :
    HighSquare k (slots σ h) ∧
      ∀ i, algebraMap E M (Algebra.norm E z) * slots σ h i^2 = slots σ z i := by
  let a := algebraMap E M (Algebra.norm E z)
  have ha : a ≠ 0 := (map_ne_zero_iff _ (algebraMap E M).injective).mpr
    (Algebra.norm_ne_zero_iff.mpr hz)
  have he (i) : slots σ h i^2 = a⁻¹ * slots σ z i := by
    unfold slots a
    rw [← map_pow,hh,normRatio,map_div₀,AlgHom.commutes,div_eq_inv_mul]
  have hn (i) : slots σ h i ≠ 0 := by
    intro ht'
    apply mul_ne_zero (inv_ne_zero ha) (slots_nonzero σ hz i)
    rw [← he,ht'];norm_num
  refine ⟨⟨ht,hn,fun i j h' => hi (mul_left_cancel₀ (inv_ne_zero ha)
    ((he i).symm.trans (h'.trans (he j)))),?_⟩,fun i => ?_⟩
  · rw [funext he,crossRank_scale (inv_ne_zero ha),hr]
  · rw [he,mul_inv_cancel_left₀ ha]

omit [Algebra k Ω] [IsScalarTower k M Ω] in
theorem align_root [FiniteDimensional E A] [IsAlgClosed Ω] {v : Label → Ω}
    (hh : h^2 = normRatio E z) (he : ∀ i, v i^2 = algebraMap M Ω (slots σ z i)) :
    HighSquare k (slots σ h) ∧ ∃ c : Ω, c ≠ 0 ∧
      ∀ i, v i^2 = (c * algebraMap M Ω (slots σ h i))^2 := by
  obtain ⟨hs,hf⟩ := norm_slots σ hz hi hr ht hh
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap M Ω (algebraMap E M (Algebra.norm E z))) (by decide : 0 < 2)
  have hn : c ≠ 0 := by
    intro hc'
    apply (map_ne_zero_iff _ (algebraMap M Ω).injective).mpr
      ((map_ne_zero_iff _ (algebraMap E M).injective).mpr (Algebra.norm_ne_zero_iff.mpr hz))
    rw [← hc,hc'];norm_num
  refine ⟨hs,c,hn,fun i => ?_⟩
  rw [he,mul_pow,hc,← map_pow,← map_mul,hf]

end Septic
