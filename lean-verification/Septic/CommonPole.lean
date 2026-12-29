import Septic.LineCoordinate

/-! Записка 50. Действие порядка семь на рациональной кривой. Выбор координаты с общей точкой полюса. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

variable [CharZero M] [IsAlgClosed F] {σ : M ≃ₐ[F] M}

omit [IsAlgClosed F] in
theorem finite_shift (hs : σ^7 = 1) (a : F) (he : σ x = x + algebraMap F M a) : σ x = x := by
  let c := algebraMap F M a
  have hh (n : ℕ) : (σ^n) x = x + (n:M)*c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (σ^n) (σ x) = _
      rw [he,map_add,AlgEquiv.commutes,ih,Nat.cast_succ]
      unfold c
      ring
  have hm := hh 7
  rw [hs] at hm
  have hz : (7:M)*c = 0 := by
    have hu : x + (7:M)*c = x + 0 := by simpa using hm.symm
    exact add_left_cancel hu
  have hc : c = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  exact he.trans ((congrArg (x+·) hc).trans (add_zero _))

theorem line_difference (h : LineCoord F x) (hs : σ^7 = 1) (hn : σ ≠ 1) :
    Transcendental F (σ x-x) := by
  intro ha
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F M)] at hm
  obtain ⟨a,he⟩ := mem_bot.mp hm
  exact h.moved σ hn (finite_shift hs a (by rw [he]; ring))

omit [CharZero M] [IsAlgClosed F] in
theorem pole_of_zero (h : LineCoord F x) (hv : v x < 1) : 1 < v x⁻¹ := by
  have hz : x ≠ 0 := fun he => h.ne 0 (he.trans (map_zero _).symm)
  exact (order_neg v (inv_ne_zero hz)).mp (by
    rw [inv_order]
    exact neg_neg_of_pos ((order_pos v hz).mpr hv))

theorem common_pole (hc : CurveField F M) (h : LineCoord F x) (hs : σ^7 = 1) (hn : σ ≠ 1) :
    ∃ (y : M) (v : Valuation M ℤᵐ⁰), LineCoord F y ∧ CurvePlace F v ∧
      SinglePole F v 1 y ∧ SinglePole F v 1 (σ y) := by
  have hh := line_difference h hs hn
  obtain ⟨v,hv,ho⟩ := hc.pole_exists (inverse_transcendental hh)
  rw [inv_order] at ho
  have hx : v (σ x - x) < 1 := (order_pos v (sub_ne_zero.mpr (h.moved σ hn))).mp (by omega)
  by_cases hp : 1 < v x
  · have hm : 1 < v (σ x) := by rw [v.map_eq_of_sub_lt (hx.trans hp)];exact hp
    exact ⟨_,v,h,hv,h.pole hc hv hp,(h.map σ).pole hc hv hm⟩
  obtain ⟨a,ha⟩ := hc.residue hv (le_of_not_gt hp)
  have he : v (σ x - algebraMap F M a) < 1 := by
    simpa using v.map_add_lt hx ha
  have ht := (h.shift a).inv
  refine ⟨_,v,ht,hv,ht.pole hc hv (pole_of_zero (h.shift a) ha),(ht.map σ).pole hc hv ?_⟩
  rw [map_inv₀,map_sub,AlgEquiv.commutes]
  exact pole_of_zero ((h.map σ).shift a) he

end Septic.Descent
