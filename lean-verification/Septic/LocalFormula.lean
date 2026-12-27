import Septic.MarkedFormula

/-! Записка 45. Суммирование локальной формулы по 35 тройкам.
Чётность у неотмеченной точки равна нулю. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {t w : Label → M} {p q s : M} {u : Label → Resid v.valuationSubring}
    {U r : Resid v.valuationSubring} {d : SignProfile} {i j k : Label}

namespace SignLimit
variable (h : SignLimit v t w p q s u U r d)
include h

theorem separated : SeparatedValues v t :=
  fun i j hij => ((h.labels i).sub (h.labels j)).val_eq (sub_ne_zero.mpr (h.inj.ne hij))

theorem unmarked (he : d.mark = none) (i : Label) : u i ≠ U :=
  fun hi => by simpa [he] using (h.marked i).mpr hi

theorem even (he : d.mark = none) : oddCount v t p = 0 := by
  apply sum_eq_zero
  intro i _
  have hn := ((h.labels i).sub h.left).order_zero (sub_ne_zero.mpr (h.unmarked he i))
  simp [fiberMult,hn]

theorem minimum {y : Label → M} (hy : BranchFiber y t p q s)
    (hw : w = fiberVector y t q) : commonOrder v w = 0 := by
  have he := hy.common_order (fun i => (h.labels i).val_le) h.separated
  rw [h.unit.order_zero (pow_ne_zero 2 h.scale),← hw] at he
  have hl := order_nonneg v h.left.val_le
  have hr := order_nonneg v h.right.val_le
  unfold poleOrder at he
  omega

variable [CharZero (Resid v.valuationSubring)]

theorem local_weight (hw : commonOrder v w = 0) (hp : ∀ i, t i-p ≠ 0) :
    d.LocalWeight (placeOrder v (p-q)) (oddCount v t p) (tripleWeight v t w) := by
  have ho := oddCount_le_one h.separated hp
  refine ⟨h.mult_pos,by omega,by omega,?_⟩
  by_cases hm : d.mark = none
  · refine Or.inl ⟨hm,by rw [h.even hm]; rfl,?_⟩
    rw [← ordinary_sum]
    apply sum_congr rfl
    intro T _
    rw [tripleOrder,hw,sub_zero,monoTriple_apply]
    let f := triLabels T
    exact h.ordinary (h.unmarked hm (f 0)) (h.unmarked hm (f 1)) (h.unmarked hm (f 2))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
  · obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp hm
    obtain ⟨b,z,B,ha⟩ := h.anchor hl
    obtain ⟨ha',hb,hc⟩ := ha.order_pair
    refine Or.inr ⟨hm,_,_,ha',hb,hc,?_⟩
    rw [← marked_sum (d.outside l hl)]
    apply sum_congr rfl
    intro T _
    rw [tripleOrder,hw,sub_zero,monoTriple_apply,monoTriple_apply]
    let f := triLabels T
    exact h.any_mark hl ha (f.injective.ne (show (0 : Fin 3) ≠ 1 by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))

end SignLimit
end Septic
