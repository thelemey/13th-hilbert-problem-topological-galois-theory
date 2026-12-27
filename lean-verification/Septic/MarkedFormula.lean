import Septic.OrdinaryOrder

/-! Записка 45. Две окраски отмеченной метки дают локальный
порядок для всех троек одновременно с одной и той же парой весов. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {t w : Label → M} {p q s : M} {u : Label → Resid v.valuationSubring}
    {U r : Resid v.valuationSubring} {d : SignProfile} {i j k : Label}
    [CharZero (Resid v.valuationSubring)]

theorem monoTriple_cycle (A : Finset Label) (i j k : Label) :
    monoTriple' A i j k = monoTriple' A j k i := by
  have he (a b c : Prop) : (a ∧ b ∧ c) ↔ b ∧ c ∧ a := by tauto
  unfold monoTriple'
  simp only [he (i ∈ A) (j ∈ A) (k ∈ A),he (i ∉ A) (j ∉ A) (k ∉ A)]

theorem monoTriple_apply (A : Finset Label) (T : LabelSet 3) :
    monoTriple A T = monoTriple' A (triLabels T 0) (triLabels T 1) (triLabels T 2) := by
  have he (B : Finset Label) :
      T.val ⊆ B ↔ triLabels T 0 ∈ B ∧ triLabels T 1 ∈ B ∧ triLabels T 2 ∈ B := by
    change (T.val : Set Label) ⊆ (B : Set Label) ↔ _
    rw [← triLabels_range,Set.range_subset_iff]
    simp [Fin.forall_fin_succ]
  simp only [monoTriple,monoTriple',he,mem_compl]

namespace SignLimit
variable (h : SignLimit v t w p q s u U r d)
include h

variable {l : Label} {b z : M} {B : Resid v.valuationSubring}

theorem first (hm : d.mark = some i) (a : MarkedAt v p q s b z (t i) (w i) U r B)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    placeOrder v (signDet (t i) (t j) (t k) (w i) (w j) (w k)) =
    placeOrder v (deviation p q b z (t i) (w i)) * monoTriple' (insert i d.A) i j k +
    placeOrder v (deviation p q b (-z) (t i) (w i)) * monoTriple' d.A i j k := by
  have he := (h.marked i).mp hm
  have hj : u j ≠ U := he ▸ h.inj.ne hij.symm
  have hk : u k ≠ U := he ▸ h.inj.ne hik.symm
  by_cases hj' : j ∈ d.A <;> by_cases hk' : k ∈ d.A <;>
    simp [monoTriple',hj',hk',d.outside i hm,hij.symm,hik.symm]
  · exact a.common_order (h.labels j) (h.labels k) hj hk (h.inj.ne hjk)
      (h.pos hj') (h.pos hk') (h.sq j) (h.sq k)
  · exact a.flip.mixed_order (h.labels j) (h.labels k) hj hk (h.minus_neg hj') (h.minus_pos hk')
  · exact a.mixed_order (h.labels j) (h.labels k) hj hk (h.neg hj') (h.pos hk')
  · exact a.flip.common_order (h.labels j) (h.labels k) hj hk (h.inj.ne hjk)
      (h.minus_pos hj') (h.minus_pos hk') (h.sq j) (h.sq k)

theorem any_mark (hm : d.mark = some l) (a : MarkedAt v p q s b z (t l) (w l) U r B)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    placeOrder v (signDet (t i) (t j) (t k) (w i) (w j) (w k)) =
    placeOrder v (deviation p q b z (t l) (w l)) * monoTriple' (insert l d.A) i j k +
    placeOrder v (deviation p q b (-z) (t l) (w l)) * monoTriple' d.A i j k := by
  by_cases hi : i = l
  · subst l; exact h.first hm a hij hik hjk
  by_cases hj : j = l
  · subst l
    rw [signDet_cycle,monoTriple_cycle,monoTriple_cycle d.A]
    exact h.first hm a hjk hij.symm hik.symm
  by_cases hk : k = l
  · subst l
    rw [signDet_cycle,signDet_cycle,monoTriple_cycle,monoTriple_cycle,monoTriple_cycle d.A,
      monoTriple_cycle d.A]
    exact h.first hm a hik.symm hjk.symm hij
  have he := (h.marked l).mp hm
  have hu : monoTriple' (insert l d.A) i j k = monoTriple' d.A i j k := by
    simp [monoTriple',hi,hj,hk]
  rw [hu,← add_mul,a.order_pair.2.2]
  exact h.ordinary (he ▸ h.inj.ne hi) (he ▸ h.inj.ne hj) (he ▸ h.inj.ne hk) hij hik hjk

end SignLimit
end Septic
