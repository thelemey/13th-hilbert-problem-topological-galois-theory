import Septic.Reduction
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Finset.Max

/-! Записка 59. §3. Предельный член алгебраического соотношения повторяется при любом ранге. -/
namespace Septic.Places
open scoped Classical
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
open Polynomial Finset
variable {V : ValuationSubring Ω} {z : Ω}

theorem repeated (V : ValuationSubring Ω) {f : ℕ → Ω} {s : Finset ℕ}
    (hs : ∑ i ∈ s, f i = 0) (hn : ∃ i ∈ s, f i ≠ 0) :
    ∃ i j : ℕ, i < j ∧ V.valuation (f i) = V.valuation (f j) ∧ f i ≠ 0 ∧ f j ≠ 0 := by
  obtain ⟨a,ha,hf⟩ := hn
  obtain ⟨j,hj,hm⟩ := exists_max_image s (fun i => V.valuation (f i)) ⟨a,ha⟩
  have hh : V.valuation (f j) ≠ 0 :=
    (lt_of_lt_of_le (lt_of_le_of_ne zero_le' ((map_ne_zero _).mpr hf).symm) (hm a ha)).ne'
  letI : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  have ht : ∃ i ∈ s \ {j}, V.valuation (f i) = V.valuation (f j) := by
    by_contra! h
    have he := V.valuation.map_sum_eq_of_lt hj hh
      (fun i hi => lt_of_le_of_ne (hm _ (mem_sdiff.mp hi).1) (h i hi))
    rw [hs,map_zero] at he
    exact hh he.symm
  obtain ⟨i,hi,he⟩ := ht
  have hz : f j ≠ 0 := (map_ne_zero _).mp hh
  have hx : f i ≠ 0 := (map_ne_zero _).mp (he.symm ▸ hh)
  rcases lt_or_gt_of_ne (show i ≠ j from fun h =>
    (mem_sdiff.mp hi).2 (mem_singleton.mpr h)) with h|h
  · exact ⟨i,j,h,he,hx,hz⟩
  exact ⟨j,i,h,he.symm,hz,hx⟩

theorem value_power (V : ValuationSubring Ω) (hz : z ≠ 0) (ha : IsAlgebraic K z) :
    ∃ (n : ℕ) (b : K), 0 < n ∧ V.valuation z ^ n = V.valuation (algebraMap K Ω b) := by
  obtain ⟨p,hp,he⟩ := ha
  let f (i : ℕ) := algebraMap K Ω (p.coeff i) * z^i
  have hs : ∑ i ∈ range (p.natDegree+1), f i = 0 := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self _)] at he
    simpa only [Algebra.smul_def] using he
  have hn : f p.natDegree ≠ 0 := mul_ne_zero
    ((map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ hz)
  obtain ⟨i,j,h,hm,_,hj⟩ := repeated V hs
    ⟨_,mem_range.mpr (Nat.lt_succ_self _),hn⟩
  have hb : V.valuation (algebraMap K Ω (p.coeff j)) ≠ 0 :=
    (map_ne_zero _).mpr (left_ne_zero_of_mul hj)
  refine ⟨j-i,p.coeff i / p.coeff j,Nat.sub_pos_of_lt h,?_⟩
  rw [map_div₀,map_div₀,eq_div_iff hb]
  apply mul_right_cancel₀ (pow_ne_zero i ((map_ne_zero V.valuation).mpr hz))
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel h.le,mul_comm]
  unfold f at hm
  rw [map_mul,map_mul,map_pow,map_pow] at hm
  exact hm.symm

end Septic.Places
