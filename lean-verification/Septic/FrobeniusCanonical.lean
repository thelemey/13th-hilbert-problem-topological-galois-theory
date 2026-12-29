import Septic.FrobeniusPreserve
import Septic.FrobeniusFunctor

/-! Записка 54. §5. Канонический оператор Картье на поле кривой характеристики 17. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable (h : CurveField k R)

include h

theorem has_coordinate : ∃ t : R, t ∉ pBase k R := by
  letI : Algebra.Transcendental k R := by
    rw [Algebra.transcendental_iff_not_isAlgebraic,← trdeg_eq_zero_iff,h.trdeg]
    norm_num
  obtain ⟨t,ht⟩ := Algebra.Transcendental.transcendental (R := k) (A := R)
  have he : finrank (pBase k R) R = 17 := rank_seventeen h ht
  by_contra! hh
  have hn := IntermediateField.finrank_eq_one_iff_eq_top.mpr
    (show pBase k R = ⊤ from top_unique fun a _ => hh a)
  omega

noncomputable def Cartier (ω : Ω[R⁄k]) := cartier h (Classical.choose_spec (has_coordinate h)) ω

theorem Cartier.coordinate (hx : x ∉ pBase k R) (ω : Ω[R⁄k]) :
    Cartier h ω = cartier h hx ω := cartier_independent h _ hx ω

theorem Cartier.kernel : Cartier h ω = 0 ↔ Exact ω :=
  cartier_kernel h (Classical.choose_spec (has_coordinate h))

theorem Cartier.regular (hr : Holomorphic ω) : Holomorphic (Cartier h ω) :=
  cartier_regular h (Classical.choose_spec (has_coordinate h)) hr

theorem Cartier.add (ω η : Ω[R⁄k]) : Cartier h (ω+η) = Cartier h ω + Cartier h η :=
  cartier_add h (Classical.choose_spec (has_coordinate h)) ω η

theorem Cartier.scale (a : R) (ω : Ω[R⁄k]) :
    Cartier h (a^17 • ω) = a • Cartier h ω :=
  cartier_scale h (Classical.choose_spec (has_coordinate h)) a ω

theorem Cartier.push {S : Type} [Field S] [Algebra k S] [CharP S 17] (hs : CurveField k S)
    (u : R →ₐ[k] S) (ω : Ω[R⁄k]) :
    Cartier hs (Monodromy.push u ω) = Monodromy.push u (Cartier h ω) :=
  cartier_push h (Classical.choose_spec (has_coordinate h)) hs
    (Classical.choose_spec (has_coordinate hs)) u ω

end Septic.Frobenius
