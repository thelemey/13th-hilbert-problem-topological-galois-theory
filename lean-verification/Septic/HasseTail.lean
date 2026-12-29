import Septic.HasseEquivariance

/-! Записка 55. §3. Для четырёх последних координат дополнительных миноров всего шесть. Их значения и знаки получены перестановками меток. -/
namespace Septic.HasseWitt
open Finset Matrix Frobenius
open scoped Classical
variable {M N : Type} [Field M] [Field N] {four : Bool}
    {W : Label → Label → M} {i j : Label}

open Equiv

def tailIndex (a : Fin 4) : Label := ⟨a.val+3,by omega⟩

def tailRows (M : Type) [Field M] (a : Fin 4) := unitRow M (tailIndex a)

noncomputable def tailMinor (M : Type) [Field M] (i j : Label) :=
  kernelMinor M i j true (tailRows M)

theorem tail_repeated (M : Type) [Field M] (a : Fin 4) (j : Label) :
    tailMinor M (tailIndex a) j = 0 ∧ tailMinor M j (tailIndex a) = 0 := by
  rw [tailMinor,tailMinor,kernel_full,kernel_full]
  have h1 : (1:Label) ≠ tailIndex a := by fin_cases a <;> decide
  have h2 : (2:Label) ≠ tailIndex a := by fin_cases a <;> decide
  constructor
  · apply det_zero_of_row_eq h1
    fin_cases a <;> rfl
  · apply det_zero_of_row_eq h2
    fin_cases a <;> rfl

theorem tail_diag (M : Type) [Field M] (i : Label) : tailMinor M i i = 0 := by
  rw [tailMinor,kernel_full]
  exact det_zero_of_row_eq (by decide : (1:Label) ≠ 2) rfl

theorem tail_one (M : Type) [Field M] : tailMinor M 1 2 = 1 := by
  let B := fullRows 1 2 (tailRows M)
  have he (i : Label) (hi : i ≠ 0) : B i = unitRow M i := by
    fin_cases i
    · exact (hi rfl).elim
    all_goals rfl
  rw [tailMinor,kernel_full,det_of_upperTriangular]
  · apply prod_eq_one
    intro i _
    by_cases hi : i = 0
    · subst i;rfl
    change B i i = 1
    rw [he i hi,unitRow,if_pos rfl]
  intro i j h
  change j < i at h
  change B i j = 0
  rw [he i (ne_of_gt ((Fin.zero_le j).trans_lt h)),unitRow,if_neg h.ne']

theorem tail_permute (M : Type) [Field M] (g : Perm Label)
    (hg : ∀ a, g (tailIndex a) = tailIndex a) (i j : Label) :
    tailMinor M i j = (g.sign : M) * tailMinor M (g i) (g j) := by
  have hh : (fun (a : Positions true) l => tailRows M a (g l)) = tailRows M := by
    funext a l
    change (if tailIndex a = g l then (1:M) else 0) = if tailIndex a = l then 1 else 0
    have hu : tailIndex a = g l ↔ tailIndex a = l := by
      conv_lhs => lhs;rw [← hg a]
      exact g.injective.eq_iff
    simp only [hu]
  have he := permute_kernel g i j true (tailRows M)
  rw [hh] at he
  exact he

end Septic.HasseWitt
