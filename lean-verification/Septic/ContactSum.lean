import Septic.ContactPattern

/-! Записка 51. Сумма по упорядоченным парам и поправка от одной метки. -/
namespace Septic.Parameters
open Finset
variable {f : Label → Label → ℤ} {e : Label} {m : ℤ}

noncomputable def total (f : Label → Label → ℤ) := ∑ i, ∑ j ∈ univ.erase i, f i j

theorem row_bound (h : Pattern f e m) (i : Label) :
    ∑ j ∈ univ.erase i, f i j ≤ 6*m := by
  refine (sum_le_sum (s := univ.erase i) (fun j hj => h.le i j (ne_of_mem_erase hj).symm)).trans ?_
  simp [Label,card_erase_of_mem]

theorem Pattern.total_le (h : Pattern f e m) : total f ≤ 42*m := by
  have hh := sum_le_sum (s := univ) (fun i _ => row_bound h i)
  unfold total
  refine hh.trans ?_
  simp [Label]
  omega

theorem Pattern.total_exception (h : Pattern f e m) (hs : ∀ i, ∀ j, f i j = f j i)
    (hz : ∀ i, i ≠ e → f e i = 0) : total f ≤ 30*m := by
  have he : ∑ j ∈ univ.erase e, f e j = 0 :=
    sum_eq_zero fun j hj => hz _ (ne_of_mem_erase hj)
  have hi (i) (hi : i ∈ univ.erase e) : ∑ j ∈ univ.erase i, f i j ≤ 5*m := by
    have hn := ne_of_mem_erase hi
    have hh : e ∈ univ.erase i := mem_erase.mpr ⟨hn.symm,mem_univ _⟩
    rw [← add_sum_erase _ _ hh,hs,hz _ hn,zero_add]
    refine (sum_le_sum (s := (univ.erase i).erase e)
      (fun j hj => h.le i j (ne_of_mem_erase (mem_of_mem_erase hj)).symm)).trans ?_
    rw [sum_const,card_erase_of_mem hh,card_erase_of_mem (mem_univ i)]
    simp [Label]
  unfold total
  rw [← add_sum_erase _ _ (mem_univ e),he,zero_add]
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,card_erase_of_mem (mem_univ e)]
  simp [Label]
  omega

end Septic.Parameters
