import Septic.WildMeromorphic

/-! Записка 56. §2. Коэффициент простого полюса в разложении по семнадцатым степеням. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K 17] [IsAlgClosed k]
    (h : CurveField k K) {v : Valuation K ℤᵐ⁰} {t : K} {d : Derivation k K K}
    {ω : Ω[K⁄k]}

def rotate (b : ℕ → K) (t : K) : ℕ → K
  | 0 => b 16 * t
  | i+1 => b i

omit [CharP K 17] in
theorem rotate_sum (b : ℕ → K) (t : K) :
    (∑ i ∈ range 17, b i ^ 17 * t^i) * t = ∑ i ∈ range 17, rotate b t i ^ 17 * t^i := by
  conv_lhs => rw [show 17 = 16+1 from rfl,sum_range_succ,add_mul,sum_mul]
  conv_rhs => rw [show 17 = 16+1 from rfl,sum_range_succ']
  simp only [rotate,pow_zero,mul_one,mul_pow,pow_succ t 16,mul_assoc]
  simp only [pow_succ,mul_assoc]

omit [CharP K 17] in
theorem early_integral (hp : UniformizerAt v t) {b : ℕ → K}
    (hi : v ((∑ i ∈ range 17, b i^17*t^i)*t) ≤ 1) :
    v (b 16*t) ≤ 1 ∧ v (∑ i ∈ range 16, b i^17*t^i) ≤ 1 := by
  rw [rotate_sum] at hi
  have hh := digits_integral hp hi
  refine ⟨hh 0 (by decide),v.map_sum_le ?_⟩
  intro i hi
  have hb : v (b i) ≤ 1 := hh (i+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))
  rw [map_mul,map_pow,map_pow]
  exact mul_le_one₀ (pow_le_one₀ zero_le' hb) zero_le' (pow_le_one₀ zero_le' hp.small.le)

include h in
theorem pole_expansion (hp : UniformizerAt v t) (hd : d t = 1)
    (hi : v (d.liftKaehlerDifferential ω * t) ≤ 1) :
    ∃ c : K, v c ≤ 1 ∧
      d.liftKaehlerDifferential ω * t =
        c*t + (d.liftKaehlerDifferential (Cartier h ω) * t)^17 ∧
      v (d.liftKaehlerDifferential (Cartier h ω) * t) ≤ 1 := by
  have ht := uniformizer_outside k hp
  obtain ⟨b,hb⟩ := decomposition h ht (d.liftKaehlerDifferential ω)
  rw [hb] at hi
  obtain ⟨hu,he⟩ := early_integral hp hi
  rw [Cartier.coordinate h ht,cartier_expansion h ht hd hb,evaluate_pure d hd]
  refine ⟨_,he,?_,hu⟩
  rw [hb,show 17 = 16+1 from rfl,sum_range_succ,add_mul,mul_pow,pow_succ t 16,mul_assoc]

end Septic.Wild
