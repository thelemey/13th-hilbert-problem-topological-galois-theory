import Septic.SignChoice
import Septic.LocalFormula
import Septic.SignSupport

/-! Записка 45. Нормированная конечная карта. Целость корней
следует из уравнений квадратов, включая отмеченную метку. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}

theorem reduce_integral {x : M} (h : v x ≤ 1) : ∃ a, Reduces v.valuationSubring x a :=
  ⟨_,⟨x,h⟩,rfl,rfl⟩

structure FiniteFiber (v : Valuation M ℤᵐ⁰) (y t : Label → M) (p q s : M)
    : Prop extends BranchFiber y t p q s where
  sep : SeparatedValues v t
  integral : ∀ i, v (t i) ≤ 1
  left_le : v p ≤ 1
  right_le : v q ≤ 1
  unit : v s = 1

namespace FiniteFiber
variable (h : FiniteFiber v y t p q s)
include h

theorem diag : diagonalOrder v p q = placeOrder v (p-q) := by
  have ha := order_nonneg v h.left_le
  have hb := order_nonneg v h.right_le
  unfold diagonalOrder poleOrder
  omega

theorem minimum : commonOrder v (fiberVector y t q) = 0 := by
  have ha := order_nonneg v h.left_le
  have hb := order_nonneg v h.right_le
  have he := h.common_order h.integral h.sep
  rw [order_of_unit _ h.unit] at he
  unfold poleOrder at he
  omega

theorem residues : ∃ u z : Label → Resid v.valuationSubring, Function.Injective u ∧
    (∀ i, Reduces v.valuationSubring (t i) (u i)) ∧
    (∀ i, Reduces v.valuationSubring (fiberVector y t q i) (z i)) := by
  choose u hu using fun i => reduce_integral (h.integral i)
  have he (i : Label) : v (fiberVector y t q i) ≤ 1 := by
    have hh := h.coordinate_order h.integral i
    have hm := h.common_order h.integral h.sep
    rw [h.minimum] at hm
    exact le_of_not_gt fun hn => by
      have hl := order_of_pole v hn
      omega
  choose z hz using fun i => reduce_integral (he i)
  refine ⟨u,z,?_,hu,hz⟩
  intro i j hij
  by_contra hn
  have ht := ((hu i).sub (hu j)).val_lt.mpr (sub_eq_zero.mpr hij)
  rw [h.sep i j hn] at ht
  exact lt_irrefl _ ht

theorem on_diag (hd : 0 < diagonalOrder v p q) :
    ∃ u U r d, SignLimit v t (fiberVector y t q) p q s u U r d := by
  obtain ⟨u,z,hu,ht,hw⟩ := h.residues
  obtain ⟨a,ha⟩ := reduce_integral h.left_le
  obtain ⟨b,hb⟩ := reduce_integral h.right_le
  obtain ⟨c,hc⟩ := reduce_integral h.unit.le
  rw [h.diag] at hd
  have he := sub_eq_zero.mp ((ha.sub hb).val_lt.mp
    ((order_pos _ (sub_ne_zero.mpr h.distinct)).mp hd))
  subst b
  have hh (i : Label) : z i ^ 2 = c*((u i-a)*(u i-a)) := by
    apply ((hw i).pow 2).unique
    unfold fiberVector
    rw [h.seven_squares]
    exact hc.mul (((ht i).sub ha).mul ((ht i).sub hb))
  have hn : c ≠ 0 := fun h0 => (not_lt_of_ge h.unit.ge) (hc.val_lt.mpr h0)
  obtain ⟨r,d,hr,hs,hm,hz⟩ := choose_sign hu hn hh
  exact ⟨u,a,r,d,h.distinct,hr,hu,ha,hb,hs ▸ hc,ht,fun i => hz i ▸ hw i,h.seven_squares,hm⟩

end FiniteFiber
end Septic
