import Septic.NinetyPolynomial
import Septic.MovingPoles

/-! Записка 52. Над бесконечностью порядок полюса умножается на семь. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

theorem val_shift (hx : 1 < v x) (hy : v y ≤ 1) : v (x-y) = v x := by
  apply v.map_eq_of_sub_lt
  rw [sub_right_comm,sub_self,zero_sub,v.map_neg]
  exact hy.trans_lt hx

theorem val_pole (hv : CurvePlace k v) (hx : 1 < v x) (l : k) :
    v (f (algebraMap k M l) x) = v (x^7) := by
  simp only [f,map_mul,map_pow,val_shift hx (map_one v).le,val_shift hx (hv.2 l)]
  rw [← pow_add,← pow_succ]

theorem val_regular (hv : CurvePlace k v) (hx : v x ≤ 1) (l : k) :
    v (f (algebraMap k M l) x) ≤ 1 := by
  have he := v.map_sub_le hx (map_one v).le
  have hu := v.map_sub_le hx (hv.2 l)
  simp only [f,map_mul,map_pow]
  exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ zero_le' hx) zero_le'
    (pow_le_one₀ zero_le' he)) zero_le' hu

theorem pole_formula (hv : CurvePlace k v) (l : k) (x : M) :
    poleOrder v (f (algebraMap k M l) x) = 7*poleOrder v x := by
  unfold poleOrder
  rcases le_or_gt (v x) 1 with hx|hx
  · have hh := order_nonneg _ (val_regular hv hx l)
    have hu := order_nonneg _ hx
    omega
  have hu : placeOrder v (f (algebraMap k M l) x) = placeOrder v (x^7) := by
    unfold placeOrder
    rw [val_pole hv hx]
  rw [hu,order_power]
  omega

theorem equal_poles (hv : CurvePlace k v)
    (he : f (algebraMap k M l) x = f (algebraMap k M l) y) :
    poleOrder v x = poleOrder v y := by
  have hu := congrArg (poleOrder v) he
  rw [pole_formula hv,pole_formula hv] at hu
  omega

end Septic.Ninety
