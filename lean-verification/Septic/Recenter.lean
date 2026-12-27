import Septic.FiberInversion

/-! Записка 45. Нормализация конечной карты в произвольной
точке, в том числе при одновременных полюсах. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}
    {l z a b : M}

theorem unit_of_order (ha : a ≠ 0) (ho : placeOrder v a = 0) : v a = 1 :=
  le_antisymm (le_of_not_gt (fun he => (order_neg v ha).mpr he |>.ne ho))
    (le_of_not_gt (fun he => (order_pos v ha).mpr he |>.ne ho.symm))

structure Recenter (v : Valuation M ℤᵐ⁰) (y t : Label → M) (p q s l z : M)
    : Prop extends BranchFiber y t p q s where
  sep : SeparatedValues v t
  integral : ∀ i, v (t i) ≤ 1
  center : v l ≤ 1
  labels : ∀ i, v (t i-l) = 1
  lp : 1 ≤ v (p-l)
  lq : 1 ≤ v (q-l)
  nz : z ≠ 0
  order : placeOrder v z = commonOrder v (fiberVector y t q)

theorem BranchFiber.recenter {k : Type} [Field k] [CharZero k] [Algebra k M]
    {D : IntermediateField k M} (h : BranchFiber y t p q s)
    (hd : ∀ a ∈ D, a ∈ v.valuationSubring) (ht : ∀ i, t i ∈ D) :
    ∃ l ∈ D, ∃ z, Recenter v y t p q s l z := by
  classical
  obtain ⟨l,hl,he⟩ := chart_center hd (insert p (insert q (univ.image t)))
  obtain ⟨z,hz,ho⟩ := h.normalizer v
  refine ⟨l,hl,z,h,constant_sep hd ht h.inj,fun i => hd _ (ht i),hd _ hl,?_,
    he p (by simp),he q (by simp),hz,ho⟩
  intro i
  exact le_antisymm (v.map_sub_le (show v (t i) ≤ 1 from hd _ (ht i)) (hd _ hl))
    (he (t i) (by simp))

namespace Recenter
variable (h : Recenter v y t p q s l z)
include h

theorem ht (i : Label) : t i-l ≠ 0 := chart_ne (h.labels i).ge

theorem finite : FiniteFiber v (invRoots l z q y) (recipAt l ∘ t)
    (recipAt l p) (recipAt l q) (invScale l z p q s) := by
  have hh := h.inversion h.ht (chart_ne h.lp) (chart_ne h.lq) h.nz
  refine ⟨hh,?_,fun i => recip_le (h.labels i).ge,recip_le h.lp,recip_le h.lq,?_⟩
  · intro i j hij
    simp only [Function.comp_apply,recip_sub (h.ht i) (h.ht j),v.map_div,v.map_neg,map_mul,
      h.labels,h.sep i j hij,one_mul,div_one]
  · apply unit_of_order hh.scale
    have hc := h.common_order h.integral h.sep
    have hp := chart_ne h.lp
    have hq := chart_ne h.lq
    rw [invScale,order_div v (mul_ne_zero h.scale (mul_ne_zero hp hq)) (pow_ne_zero 2 h.nz),
      order_mul v h.scale (mul_ne_zero hp hq),order_mul v hp hq,center_order h.center h.lp,
      center_order h.center h.lq,order_square v h.nz,h.order]
    omega

theorem diag : diagonalOrder v (recipAt l p) (recipAt l q) = diagonalOrder v p q :=
  h.finite.diag.trans (recip_order h.center h.lp h.lq (sub_ne_zero.mpr h.distinct))

theorem mult (i : Label) : fiberMult v (recipAt l p) ((recipAt l ∘ t) i) =
    fiberMult v p (t i) :=
  recip_mult h.center (h.integral i) (h.labels i).ge h.lp (h.left i)

theorem odd : oddCount v (recipAt l ∘ t) (recipAt l p) = oddCount v t p :=
  sum_congr rfl fun i _ => by rw [h.mult]

end Recenter
end Septic
