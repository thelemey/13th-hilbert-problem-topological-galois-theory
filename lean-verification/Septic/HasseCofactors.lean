import Septic.HassePatched

/-! Записка 55. §4. Дополнительные миноры на степенных столбцах дают диагональную матрицу с единственным множителем Вандермонда. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open Matrix

noncomputable def rows (z : Label → k) (I : Parts four) (i j : Label) :=
  z j ^ (completion I i).val

theorem rows_zero (z : Label → k) (I : Parts four) (j : Label) : rows z I 0 j = 1 := by
  rw [rows,(completion_spec I).2.1,Fin.val_zero,pow_zero]

theorem rows_tail (z : Label → k) (I : Parts four) (a : Positions four) :
    rows z I (tail four a) = columns z I a := by
  funext j
  rw [rows,(completion_spec I).2.2]
  rfl

theorem rows_self (z : Label → k) (I : Parts four) :
    patchRows (rows z I) four (columns z I) = rows z I := by
  funext i
  rcases head_or_tail four i with hi|⟨a,rfl⟩
  · exact patch_head _ _ _ hi
  rw [patch_tail,rows_tail]

theorem rows_det (z : Label → k) (I : Parts four) :
    patched (rows z I) four (columns z I) = delta z := by
  have he : of (rows z I) = (vandermonde z).transpose.submatrix (completion I) id := by
    ext i j
    rw [of_apply,rows,submatrix_apply,transpose_apply,vandermonde_apply]
    rfl
  rw [patched_apply,rows_self,he,det_permute,(completion_spec I).1,det_transpose]
  simp [delta]

theorem excluded {I J : Parts four} (h : I ≠ J) :
    ∃ a : Positions four, part J a ∉ I.val := by
  have hn : ¬ J.val ⊆ I.val := fun he => h (Subtype.ext (eq_of_subset_of_card_le he
    (by rw [(mem_powersetCard.mp I.property).2,(mem_powersetCard.mp J.property).2])).symm)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  rw [← pick_image J] at hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact ⟨a,hx'⟩

theorem rows_other (z : Label → k) {I J : Parts four} (h : I ≠ J) :
    patched (rows z I) four (columns z J) = 0 := by
  obtain ⟨a,ha⟩ := excluded h
  obtain ⟨i,hi⟩ := (completion I).surjective (slotLabel J a)
  have hn (b : Positions four) : i ≠ tail four b := by
    intro he
    rw [he,(completion_spec I).2.2] at hi
    have hh : part I b = part J a := congrArg Fin.val hi
    exact ha (hh ▸ (show part I b ∈ I.val from pick_mem I b))
  have hl : i.val < 7 - exteriorSize four := (head_or_tail four i).resolve_right
    (by rintro ⟨b,hb⟩;exact hn b hb)
  rw [patched_apply]
  apply det_zero_of_row_eq (hn a)
  change patchRows _ _ _ i = patchRows _ _ _ (tail four a)
  rw [patch_head _ _ _ hl,patch_tail]
  funext j
  rw [rows,hi]
  rfl


end Wedges

end Septic.HasseWitt
