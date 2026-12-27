import Septic.SignDeterminant
import Septic.FiberDegree

/-! Записка 45, формула (4). Сумма нормированных порядков
определителей по 35 неупорядоченным тройкам. -/
namespace Septic
open Finset
open scoped WithZero

abbrev LabelSet (n : ℕ) := {T : Finset Label // T.card = n}

theorem triple_count : Fintype.card (LabelSet 3) = 35 := by
  exact (Fintype.card_finset_len (α := Label) 3).trans (by decide)

def triLabels (T : LabelSet 3) : Triple := (T.val.orderEmbOfFin T.property).toEmbedding

theorem triLabels_range (T : LabelSet 3) :
    Set.range (triLabels T) = (T.val : Set Label) :=
  range_orderEmbOfFin T.val T.property

variable {ι M : Type} [Field M] {s : Finset ι} {v : ι → Valuation M ℤᵐ⁰}
    {y t w : Label → M} {p q c : M}

def tripleSection (t w : Label → M) (T : LabelSet 3) :=
  let f := triLabels T
  signDet (t (f 0)) (t (f 1)) (t (f 2)) (w (f 0)) (w (f 1)) (w (f 2))

theorem BranchFiber.section_ne (h : BranchFiber y t p q c) (T : LabelSet 3) :
    tripleSection t (fiberVector y t q) T ≠ 0 := by
  let f := triLabels T
  exact signDet_ne (h.seven_squares (f 0)) (h.seven_squares (f 1)) (h.seven_squares (f 2))
    h.scale h.distinct (h.inj.ne (f.injective.ne (by decide)))
    (h.inj.ne (f.injective.ne (by decide))) (h.inj.ne (f.injective.ne (by decide)))

noncomputable def tripleOrder (v : Valuation M ℤᵐ⁰) (t w : Label → M) (T : LabelSet 3) : ℤ :=
  placeOrder v (tripleSection t w T) - commonOrder v w

noncomputable def tripleWeight (v : Valuation M ℤᵐ⁰) (t w : Label → M) : ℤ :=
  ∑ T : LabelSet 3, tripleOrder v t w T

theorem triple_balance (h : ∀ T, ∑ P ∈ s, placeOrder (v P) (tripleSection t w T) = 0) :
    ∑ P ∈ s, tripleWeight (v P) t w = 35 * vectorHeight s v w := by
  unfold tripleWeight tripleOrder
  rw [sum_comm]
  simp only [sum_sub_distrib,h,zero_sub,sum_const,card_univ,triple_count,nsmul_eq_mul,
    vectorHeight,Nat.cast_ofNat]

end Septic
