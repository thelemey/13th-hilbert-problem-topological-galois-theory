import Septic.HalfDivisor
import Septic.BranchTest

/-! Записка 51. Проверка квадратности в поле кривой по классу половины дивизора. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}

open Pic
variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem square_of_trivial (ho : ∀ v, CurvePlace F v → placeOrder v x = 0) : IsSquare x := by
  have ha : IsAlgebraic F x := by
    by_contra ht
    have hc : Supported F ∅ x := fun v hv hn => (hn (ho v hv)).elim
    have hh := h.positive (by simp) hc ht
    simp [mapDegree] at hh
  have he := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F M)] at he
  obtain ⟨a,rfl⟩ := mem_bot.mp he
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  exact ⟨algebraMap F M b,by rw [← map_mul,← sq,hb]⟩

theorem square_iff_class (hx : x ≠ 0) {Z : Div0 F M} (hz : Half x Z) :
    IsSquare x ↔ QuotientAddGroup.mk' (principal F M) Z = 0 := by
  constructor
  · rintro ⟨z,he⟩
    have hn : z ≠ 0 := fun hh => hx (by rw [he,hh,zero_mul])
    refine (QuotientAddGroup.eq_zero_iff Z).mpr ⟨z,hn,fun v hv => ?_⟩
    have hu := hz v hv
    rw [he,order_mul _ hn hn] at hu
    omega
  intro hc
  obtain ⟨z,hn,he⟩ := (QuotientAddGroup.eq_zero_iff Z).mp hc
  have hh : IsSquare (x/z^2) := by
    apply square_of_trivial h
    intro v hv
    rw [order_div _ hx (pow_ne_zero _ hn),order_square _ hn,← hz v hv,he v hv,sub_self]
  obtain ⟨a,ha⟩ := hh
  refine ⟨a*z,?_⟩
  rw [(div_eq_iff (pow_ne_zero _ hn)).mp ha]
  ring

theorem square_iff_half (hx : x ≠ 0) : IsSquare x ↔
    ∃ Z : Div0 F M, Half x Z ∧ QuotientAddGroup.mk' (principal F M) Z = 0 := by
  constructor
  · intro hs
    have he (v) (_ : CurvePlace F v) : 2 ∣ placeOrder v x := by
      obtain ⟨a,ha⟩ := hs
      have hn : a ≠ 0 := fun hh => hx (by rw [ha,hh,zero_mul])
      rw [ha,order_mul _ hn hn,← two_mul]
      exact dvd_mul_right _ _
    obtain ⟨Z,hz,_⟩ := (half_iff h x).mp he
    exact ⟨Z,hz,(square_iff_class h hx hz).mp hs⟩
  rintro ⟨_,hz,hc⟩
  exact (square_iff_class h hx hz).mpr hc

theorem ratios_iff_half (hn : ∀ i, X i ≠ 0) : SquareRatios X ↔
    ∀ i, ∃ Z : Div0 F M, Half (X i / X 0) Z ∧ QuotientAddGroup.mk' (principal F M) Z = 0 :=
  forall_congr' fun i => square_iff_half h (div_ne_zero (hn i) (hn 0))

end Septic.Parameters
