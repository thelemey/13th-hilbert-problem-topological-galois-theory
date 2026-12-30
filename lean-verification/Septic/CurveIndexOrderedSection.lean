import Septic.CurveIndexOrbitVieta
import Septic.PriceElementaryDivisor

/-! Записка 04. §4. Коэффициенты упорядоченного многочлена как сечения заданного веса. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
    {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]
variable {j d : ℕ} {i l : Fin 7}

theorem ordered_vieta (x : Fin 7 → D) (hn : n ≤ 7) :
    (orderedPoly x).coeff n = (-1:D)^(7-n) * Elementary.e x (7-n) := by
  have he := coeff_eval (k:=D) x (7-(7-n))
  rw [rootCoeff_vieta D (by omega),map_mul,map_pow,map_neg,map_one,Elementary.eval_e,
    Nat.sub_sub_self hn] at he
  exact he.symm

theorem ordered_section (hx : ∀ i, x i ∈ divisorSpace k f) (hn : n ≤ 7) :
    (orderedPoly x).coeff n ∈ divisorSpace k (timesDiv (7-n) f) := by
  have he := Submodule.smul_mem _ ((-1:k)^(7-n)) (Elementary.e_section hx (7-n))
  rw [Algebra.smul_def,map_pow,map_neg,map_one] at he
  rwa [ordered_vieta x hn]

theorem constant_term_ne (hz : ∀ i, x i ≠ 0) : (orderedPoly x).coeff 0 ≠ 0 := by
  rw [ordered_vieta x (by decide),Nat.sub_zero,Elementary.seventh]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (prod_ne_zero_iff.mpr (fun i _ => hz i))

theorem ordered_sparse (hj : j = 1 ∨ j = 2)
    (he : ∀ d, chosen j d → Elementary.e x d = 0) :
    orderedPoly x = sparse j ((orderedPoly x).coeff j) ((orderedPoly x).coeff 0) := by
  apply sparse_of_vanish _ hj
  intro n hn
  unfold missing at hn
  rw [ordered_vieta x (by omega),he _ (by unfold chosen;omega),mul_zero]

end Septic.CurveIndex
