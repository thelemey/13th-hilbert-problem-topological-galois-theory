import Septic.CurveIndexStarPolygons
import Septic.CurveIndexMomentTransverse

/-! Записка 04. §7. Точность проективного действия уже на C*, а значит и на S*. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical

theorem one_zero (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (i : Label) :
    ∃ x : Label → k, Star x ∧ ∀ l, x l = 0 ↔ l = i := by
  obtain ⟨x,hx,j,hj⟩ := hexagon k
  have hh := zeros_bound hx.moments hx.nonzero
  have hu (l) (hl : x l = 0) : l = j := by
    by_contra hn
    have hc : 1 < (univ.filter fun q => x q = 0).card :=
      one_lt_card.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,j,mem_filter.mpr ⟨mem_univ _,hj⟩,hn⟩
    exact (by omega : ¬ (1 < (univ.filter fun q : Fin 7 => x q = 0).card)) hc
  let e := swap i j
  obtain ⟨r,hr⟩ := hx.nonzero
  refine ⟨x ∘ e,⟨fun d => ?_,e.symm r,by simp [hr]⟩,fun l => ?_⟩
  · exact (Equiv.sum_comp e fun l => x l ^ (d.val+1)).trans (hx.moments d)
  have he : e i = j := swap_apply_left _ _
  exact ⟨fun h => e.injective ((hu (e l) h).trans he.symm),by rintro rfl;simpa [he] using hj⟩

theorem flag_faithful {m : ℕ} (hm : m ≤ 5) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    {g : Perm Label}
    (h : ∀ x : Label → k, (∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0) → (∃ i, x i ≠ 0) →
      ∃ c, ∀ i, x (g i) = c*x i) : g = 1 := by
  apply Equiv.ext
  intro i
  obtain ⟨x,hx,he⟩ := one_zero k i
  obtain ⟨c,hc⟩ := h x (fun j => hx.moments ⟨j.val,by omega⟩) hx.nonzero
  apply (he (g i)).mp
  rw [hc,(he i).mpr rfl,mul_zero]

end Septic.CurveIndex
