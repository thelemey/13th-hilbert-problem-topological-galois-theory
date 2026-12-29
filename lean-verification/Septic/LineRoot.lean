import Septic.LineMultiplicity
import Septic.QuarterFrame
import Septic.PlaceInverse

/-! Записка 51. Уравнение прямой с заданным корнем и его порядок в точке кривой. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}

noncomputable def rootOf (p q : F) : Option F := if p = 0 then none else some (-q/p)

theorem root_finite (z : F) (h : rootOf p q = some z) : p ≠ 0 ∧ p*z+q = 0 := by
  by_cases hp : p = 0
  · simp [rootOf,hp] at h
  simp only [rootOf,if_neg hp,Option.some.injEq] at h
  rw [← h]
  exact ⟨hp,by field_simp;ring⟩

theorem distinct_roots {a b : F} (h : p*b-q*a ≠ 0) : rootOf p q ≠ rootOf a b := by
  intro he
  apply h
  cases hu : rootOf a b with
  | none =>
    rw [hu] at he
    have hz (x y : F) (h : rootOf x y = none) : x = 0 := by
      by_contra hn
      simp [rootOf,hn] at h
    rw [hz _ _ he,hz _ _ hu,zero_mul,mul_zero,sub_zero]
  | some z =>
    rw [hu] at he
    linear_combination p*(root_finite z hu).2 - a*(root_finite z he).2

noncomputable def linearValue (p q : F) (x : M) := algebraMap F M p*x+algebraMap F M q

theorem linear_nonzero (hx : Transcendental F x) (h : p ≠ 0 ∨ q ≠ 0) :
    linearValue p q x ≠ 0 := by
  by_cases hp : p = 0
  · simpa [linearValue,hp] using h.resolve_left (not_not.mpr hp)
  intro he
  have hn := (map_ne_zero_iff _ (algebraMap F M).injective).mpr hp
  have hh : x = algebraMap F M (-q/p) := by
    rw [map_div₀,map_neg,eq_div_iff hn,mul_comm]
    exact eq_neg_of_add_eq_zero_left he
  exact hx (hh.symm ▸ isAlgebraic_algebraMap _)

theorem linear_order (hv : CurvePlace F v) (hx : Transcendental F x) (p q : F) :
    placeOrder v (linearValue p q x) = (mult x (rootOf p q) v : ℤ) - poleOrder v x := by
  by_cases hp : p = 0
  · simp [linearValue,rootOf,hp,mult,hv.constant_order]
  let z := -q/p
  have hz : algebraMap F M z - x ≠ 0 :=
    sub_ne_zero.mpr (fun he => hx (he ▸ isAlgebraic_algebraMap z))
  have hn := (map_ne_zero_iff _ (algebraMap F M).injective).mpr
    (neg_ne_zero.mpr hp)
  have he : linearValue p q x = algebraMap F M (-p)*(algebraMap F M z - x) := by
    have hh := (map_ne_zero_iff _ (algebraMap F M).injective).mpr hp
    simp only [linearValue,z,map_div₀,map_neg]
    field_simp
    ring
  rw [he,order_mul _ hn hz,hv.constant_order,zero_add,rootOf,if_neg hp]
  exact (eq_sub_of_add_eq (fiber_order v (p:=x) (hv.2 z)).symm)

end Septic.Parameters
