import Septic.DerivationBound

/-! Записки 45–46. Дифференцирование по униформизатору
сохраняет локальное кольцо. Доказательство через максимальную
норму производной и вычитание постоянного члена. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {R : Subalgebra F M} {d : Derivation F M M} {π : M}

def UniformizerAt (v : Valuation M ℤᵐ⁰) (π : M) := π ≠ 0 ∧ placeOrder v π = 1

theorem UniformizerAt.small (hp : UniformizerAt v π) : v π < 1 :=
  (order_pos v hp.1).mp (hp.2.symm ▸ zero_lt_one)

theorem UniformizerAt.divide (hp : UniformizerAt v π) (hx : v x < 1) : v (x/π) ≤ 1 := by
  by_cases hn : x = 0
  · rw [hn,zero_div,map_zero]; exact zero_le_one
  have he := (order_pos v hn).mpr hx
  refine le_of_not_gt fun hh => ?_
  have hl := order_of_pole v hh
  rw [order_div v hn hp.1,hp.2] at hl
  omega

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hp : UniformizerAt v π)
include h hv hp

theorem CurveField.uniformizer_bound (d : Derivation F M M) (hx : v x ≤ 1) :
    v (d x) ≤ v (d π) := by
  obtain ⟨a,ha,hm⟩ := h.derivative_max hv d
  apply (hm x hx).trans
  by_contra! hh
  obtain ⟨c,hc⟩ := h.residue hv ha
  let b := (a-algebraMap F M c)/π
  have hb : v b ≤ 1 := hp.divide hc
  have he : a = algebraMap F M c + π*b := by
    rw [show π*b = a-algebraMap F M c from mul_div_cancel₀ _ hp.1,add_sub_cancel]
  have hd : d a = π*d b + b*d π := by
    conv_lhs => rw [he,map_add,d.map_algebraMap,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul]
  have hu : v (π*d b) < v (d a) := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (hm b hb) (WithZero.zero_le _)).trans_lt
      (mul_lt_of_lt_one_left ((WithZero.zero_le _).trans_lt hh) hp.small)
  have hl := (val_mul_bound hb (le_refl (v (d π)))).trans_lt hh
  have ht := (v.map_add _ _).trans_lt (max_lt hu hl)
  rw [← hd] at ht
  exact lt_irrefl _ ht

omit [IsAlgClosed F] hv hp in
theorem CurveField.derivative_ne (hd : d ≠ 0) (hx : Transcendental F x) : d x ≠ 0 := by
  intro he
  have hb : IsTranscendenceBasis F ![x] :=
    (algebraicIndependent_iff_transcendental.mpr hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [h.trdeg])
  exact hd (derivation_zero_of_basis hb _ (by intro i; fin_cases i; exact he))

theorem CurveField.uniformizer_ne (hd : d ≠ 0) : d π ≠ 0 :=
  h.derivative_ne hd (hv.transcendental (by rw [hp.2];decide))

end Septic
