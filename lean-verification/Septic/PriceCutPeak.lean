import Septic.PriceCutPolynomial
import Septic.PriceMaxPoles

/-! Записка 58. §8. Представитель дивизора полюсов внутри заданной линейной серии. -/
namespace Septic.Price
open Finset MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k U : Type} [Field k] [Field U] [Algebra k U] {n : ℕ} {f : Fin n → U}

noncomputable def cutSpan (k : Type) [Field k] [Algebra k U] (f : Fin n → U) : Submodule k U :=
  Submodule.span k (insert 1 (Set.range f))

theorem cut_mem (k : Type) [Field k] [Algebra k U] (f : Fin n → U) (t) :
    coeff t (cutPolynomial f) ∈ cutSpan k f := by
  rcases cut_all f t with h|h|⟨i,h⟩ <;> rw [h]
  · exact Submodule.zero_mem _
  · exact Submodule.subset_span (Set.mem_insert _ _)
  exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))

theorem cutSpan_le {V : Submodule k U} (h : ∀ t, coeff t (cutPolynomial f) ∈ V) :
    cutSpan k f ≤ V := by
  apply Submodule.span_le.mpr
  rintro a (rfl|⟨i,rfl⟩)
  · rw [← cut_coeff_zero f];apply h
  have hh := h (Finsupp.single i.succ 1)
  rwa [cut_coeff_succ,Submodule.neg_mem_iff] at hh

set_option maxHeartbeats 600000 in
theorem cut_peak [CharZero U] [IsAlgClosed k] (h : CurveField k U) (f : Fin n → U) :
    ∃ z ∈ cutSpan k f, ∀ w : Point k U, Size (cutPolynomial f) w.val (max 1 (w.val z)) := by
  obtain ⟨y,hy⟩ := max_poles h (cut_monic f)
  let d (w : Point k U) := max 1 (w.val y)
  let v (w : Point k U) := w.val
  let S := {w | 1 < d w}
  have hf : S.Finite := by
    obtain ⟨T,_,ht⟩ := h.support {y}
    have hT : {w : Point k U | w.val ∈ T}.Finite :=
      T.finite_toSet.preimage Subtype.val_injective.injOn
    apply hT.subset
    intro w hw
    have hh : 1 < w.val y := (lt_max_iff.mp hw).resolve_left (lt_irrefl _)
    exact ht _ (mem_singleton_self _) w.val w.property (order_of_pole w.val hh).ne
  letI : Finite S := hf.to_subtype
  have hd (w) : 1 ≤ d w := le_max_left _ _
  have h₀ (w) : 0 < d w := zero_lt_one.trans_le (hd w)
  have he : cutSpan k f ≤ sections k v point_bound d := cutSpan_le fun t w => (hy w).1 t
  let T (w : S) := (lower v point_bound d h₀ w.val).comap (Submodule.inclusion he)
  have hn (w : S) : T w ≠ ⊤ := by
    obtain ⟨t,ht⟩ := (hy w.val).2
    let a : cutSpan k f := ⟨_,cut_mem k f t⟩
    intro hh
    have hx : a ∈ T w := by rw [hh];trivial
    exact (ne_of_lt (show v w.val (coeff t (cutPolynomial f)) < d w.val from hx)) ht
  obtain ⟨a,ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T hn
  refine ⟨a.val,a.property,fun w => ?_⟩
  have hh : max 1 (w.val a.val) = d w := by
    refine le_antisymm (max_le (hd w) (he a.property w)) ?_
    rcases (hd w).eq_or_lt with h|h
    · rw [← h];exact le_max_left _ _
    exact le_max_of_le_right (le_of_not_gt (ha ⟨w,h⟩))
  rw [hh]
  exact hy w

end Septic.Price
