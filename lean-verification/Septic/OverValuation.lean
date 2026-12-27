import Septic.AdicCenter

/-! Записка 45. Целость и обращение в нуль при переходе от
нормирования с произвольной группой значений к дискретному месту,
определённому тем же центром. -/
namespace Septic
open IsDedekindDomain IsLocalRing
open scoped WithZero
variable {M Γ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation M Γ} {v : Valuation M ℤᵐ⁰}

structure OverValuation (v : Valuation M ℤᵐ⁰) (w : Valuation M Γ) : Prop where
  integral : ∀ a, v a ≤ 1 → w a ≤ 1
  small : ∀ a, v a < 1 → w a < 1

theorem OverValuation.unit (h : OverValuation v w) {a : M} (ha : v a = 1) : w a = 1 := by
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  have he := h.integral a⁻¹ (by rw [v.map_inv,ha,inv_one])
  rw [w.map_inv] at he
  refine le_antisymm (h.integral a ha.le) ?_
  have hw : w a ≠ 0 := by
    intro hz
    have hh := congrArg w (mul_inv_cancel₀ hn)
    rw [map_mul,hz,zero_mul,map_one] at hh
    exact zero_ne_one hh
  exact (inv_le_one₀ (lt_of_le_of_ne zero_le' hw.symm)).mp he

theorem OverValuation.reflect (h : OverValuation v w) {a : M} (ha : w a ≤ 1) : v a ≤ 1 := by
  by_contra! hh
  have hu := h.small a⁻¹ (by rw [v.map_inv];exact inv_lt_one_of_one_lt₀ hh)
  have hn : a ≠ 0 := by rintro rfl; simp at hh
  have he := congrArg w (mul_inv_cancel₀ hn)
  rw [map_mul,map_one] at he
  exact (mul_lt_one_of_nonneg_of_lt_one_right ha zero_le' hu).ne he

theorem OverValuation.reflect_lt (h : OverValuation v w) {a : M} (ha : w a < 1) : v a < 1 :=
  lt_of_le_of_ne (h.reflect ha.le) (fun he => ha.ne (h.unit he))

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R M] [IsFractionRing R M]

theorem over_valuation_center (hr : ∀ a : R, w (algebraMap R M a) ≤ 1)
    {u : R} (hu : u ≠ 0) (hx : w (algebraMap R M u) < 1) :
    ∃ P : HeightOneSpectrum R, u ∈ P.asIdeal ∧ OverValuation (P.valuation M) w := by
  let f := (algebraMap R M).codRestrict w.valuationSubring.toSubring hr
  let I := (maximalIdeal w.valuationSubring).comap f
  have hi (a : R) : a ∈ I ↔ w (algebraMap R M a) < 1 := by
    change f a ∈ maximalIdeal w.valuationSubring ↔ _
    rw [w.mem_maximalIdeal_iff];rfl
  have he : I ≠ ⊥ := fun h => hu ((Ideal.mem_bot.mp (h ▸ ((hi u).mpr hx))))
  let P : HeightOneSpectrum R := ⟨I,by infer_instance,he⟩
  have hb (a : M) (ha : P.valuation M a ≤ 1) : w a ≤ 1 ∧
      (P.valuation M a < 1 → w a < 1) := by
    obtain ⟨c,hc,d,rfl⟩ := adic_local ha
    have hu : w (algebraMap R M c) = 1 :=
      le_antisymm (hr c) (le_of_not_gt fun h => hc ((hi c).mpr h))
    have hv : P.valuation M (algebraMap R M c) = 1 :=
      le_antisymm (P.valuation_le_one _) (le_of_not_gt fun h =>
        hc ((P.valuation_lt_one_iff_mem _).mp h))
    rw [w.map_div,hu,div_one,Valuation.map_div,hv,div_one,P.valuation_lt_one_iff_mem]
    exact ⟨hr d,(hi d).mp⟩
  exact ⟨P,(hi u).mpr hx,fun a ha => (hb a ha).1,fun a ha => (hb a ha.le).2 ha⟩

end Septic
