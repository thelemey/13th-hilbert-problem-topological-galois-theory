import Septic.HasseSections
import Septic.HasseLogarithmic

/-! Записка 55. §4. Получение многочлена с нужным носителем из оценки свёртки на двух картах. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius Ninety
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {a : k} {D : ℕ}
variable [IsAlgClosed k] [CharP k 17] [CharP M 17] {z : Label → M}
    (m : Cover k t z) {d : Derivation k M M} (hd : d t = t)

omit [CharP k 17] [CharP M 17] [IsAlgClosed k] in
theorem local_order (hx : x ≠ 0) (hy : w.val x ≤ w.val (d (localParameter w.val))) :
    placeOrder w.val (d (localParameter w.val)) ≤ placeOrder w.val x := by
  have hn := val_ne_zero w.val hx
  have hu : w.val (d (localParameter w.val)) ≠ 0 :=
    fun h => hn (le_antisymm (hy.trans h.le) zero_le')
  exact neg_le_neg ((WithZero.log_le_log hn hu).mpr hy)

include m hd

theorem Cover.finite_regular (hx : x ∈ k⟮t⟯) (hv : Value w t a)
    (hy : w.val x ≤ w.val (d (localParameter w.val))) : 0 ≤ placeOrder w.val x := by
  by_cases hn : x = 0
  · simp [hn,placeOrder]
  have hl := local_order (w:=w) hn hy
  rw [m.delta_finite hd hv] at hl
  have he := (m.finite_index hv).2.1
  have hu := rootMultiplicity_le_one_of_separable (disc_separable k) a
  have ht := order_nonneg _ (finite_value hv)
  let A := k⟮t-algebraMap k M a⟯
  have hh : t ∈ A := by simpa using A.add_mem (mem_adjoin_simple_self k _) (A.algebraMap_mem a)
  have hdiv := w.property.rational_order
    (show placeOrder w.val (t-algebraMap k M a) ≠ 0 by omega) (adjoin_simple_le_iff.mpr hh hx)
  rcases (show placeOrder w.val (t-algebraMap k M a) = 1 ∨
      placeOrder w.val (t-algebraMap k M a) = 2 by omega) with hh|hh
  · omega
  rw [hh] at hdiv
  omega

theorem Cover.supported (hx : x ∈ k⟮t⟯)
    (hf : ∀ w : Place k M, w.val t ≤ 1 → w.val x ≤ w.val (d (localParameter w.val)))
    (hi : ∀ w : Place k M, 1 < w.val t → w.val (x/t^D) ≤ w.val (d (localParameter w.val))) :
    ∃ P : k[X], aeval t P = x ∧ P.support ⊆ Ico 1 D := by
  apply supported_rational m.properties.1 m.trans hx
  · exact fun w _ hv => m.finite_regular hd hx hv (hf w (finite_value hv))
  · intro w hv
    by_cases hn : x = 0
    · rw [hn];exact vzero _
    have hl := local_order (w:=w) hn (hf w (finite_value hv))
    rw [m.delta_finite hd hv,map_zero,sub_zero] at hl
    rw [value_iff,map_zero,sub_zero,← order_pos _ hn]
    omega
  intro w hv
  rw [value_iff,map_zero,sub_zero]
  by_cases hn : x/t^D = 0
  · rw [hn,map_zero];exact zero_lt_one
  have hl := local_order (w:=w) hn (hi w hv)
  rw [m.delta_infinite hd hv] at hl
  exact (order_pos _ hn).mp (by omega)

end Septic.HasseWitt
