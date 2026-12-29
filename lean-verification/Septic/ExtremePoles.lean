import Septic.LeadingFour
import Septic.ContactValues
import Septic.NormCombination

/-! Записка 51. Сумма полюсов и три обычные метки с одинаковым порядком попарного совпадения. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

noncomputable def mass (v : Valuation M ℤᵐ⁰) (x : Label → M) : ℤ :=
  ∑ i, (poleOrder v (x i) : ℤ)

theorem balanced [CharZero M] (v : Valuation M ℤᵐ⁰) (hp : ∏ i, x i = -1) :
    (∀ i, x i ≠ 0) ∧ (∃ i, 0 ≤ placeOrder v (x i)) ∧ ∃ i, placeOrder v (x i) ≤ 0 := by
  have hn := prod_ne_zero_iff.mp (hp.trans_ne (neg_ne_zero.mpr one_ne_zero))
  have hs := order_product (v := v) univ x hn
  rw [hp,order_of_unit v (by rw [v.map_neg,map_one])] at hs
  refine ⟨fun i => hn i (mem_univ _),?_,?_⟩
  · by_contra! h
    exact (sum_neg (fun i (_ : i ∈ univ) => h i) univ_nonempty).ne hs.symm
  by_contra! h
  exact (sum_pos (fun i (_ : i ∈ univ) => h i) univ_nonempty).ne hs

structure Extreme (v : Valuation M ℤᵐ⁰) (x : Label → M) (e : Label)
    (n : ℤ) (i j l : Label) : Prop where
  nonneg : 0 ≤ n
  four : 4*n ≤ mass v x
  hi : i ≠ e
  hj : j ≠ e
  hl : l ≠ e
  hij : i ≠ j
  hil : i ≠ l
  hjl : j ≠ l
  pole : (poleOrder v (x i) : ℤ) = n
  pair : contact v x i j = n
  left : contact v x i l = n
  right : contact v x j l = n

theorem four_mass {i j l r : Label} (hij : i ≠ j) (hil : i ≠ l) (hir : i ≠ r)
    (hjl : j ≠ l) (hjr : j ≠ r) (hlr : l ≠ r)
    (hi : (poleOrder v (x i) : ℤ) = n) (hj : (poleOrder v (x j) : ℤ) = n)
    (hl : (poleOrder v (x l) : ℤ) = n) (hr : (poleOrder v (x r) : ℤ) = n) :
    4*n ≤ mass v x := by
  unfold mass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j,l,r} : Finset Label))
    (fun a _ _ => Int.natCast_nonneg (poleOrder v (x a))))
  simp [hij,hil,hir,hjl,hjr,hlr,hi,hj,hl,hr]
  omega

end Septic.Parameters
