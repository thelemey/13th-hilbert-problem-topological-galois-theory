import Septic.HasseDeterminants

/-! Записка 55. §5. Нумерация пятнадцати диагональных миноров независимо от индексов строк матрицы Хассе — Витта. -/
namespace Septic.HasseWitt


namespace Cycles

open Finset

def offsets (four : Bool) := if four then Table4.offsets else Table2.offsets

def codes (four : Bool) := if four then Table4.subsets else Table2.subsets

def code (four : Bool) (j : ℕ) := subCode (codes four) j

def width (four : Bool) (j : ℕ) := len (offsets four) j

theorem ordered (four : Bool) : basisCheck four (offsets four) (codes four) = true := by
  cases four
  · exact Table2.ordered
  · exact Table4.ordered

theorem safe_code (four : Bool) (j : Fin 15) :
    minor four (1:ℕ) (code four j.val) (code four j.val) < 2^512 := by
  have hs : strips four (offsets four) (codes four)
      (if four then Table4.rows else Table2.rows) = true := by
    cases four
    · exact Table2.verified
    · exact Table4.verified
  have he := (check_iff _ _).mp ((check_iff _ _).mp hs _ j.isLt) _ j.isLt
  rw [Bool.and_eq_true] at he
  exact of_decide_eq_true he.1

def partAt (four : Bool) (j : Fin 15) : Parts four :=
  ⟨selected four (code four j.val),
    mem_powersetCard.mpr (basis_spec (ordered four) j.isLt).1⟩

theorem partAt_card (four : Bool) : Fintype.card (Parts four) = 15 := by
  unfold Parts
  rw [Fintype.card_coe]
  cases four <;> decide +kernel

noncomputable def partsEquiv (four : Bool) : Fin 15 ≃ Parts four :=
  Equiv.ofBijective (partAt four) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j he => Fin.ext (basis_unique (ordered four) i.isLt j.isLt
      (congrArg Subtype.val he)), by rw [Fintype.card_fin,partAt_card]⟩)

theorem weightAt (four : Bool) (j : Fin 15) :
    partWeight (partAt four j) = width four j.val + 1 :=
  (basis_spec (ordered four) j.isLt).2.2.symm

theorem columnAt (four : Bool) (j : Fin 15) (i : Fin (exteriorSize four)) :
    part (partAt four j) i = slot (code four j.val) i.val := by
  have h : column four (code four j.val) = ⇑(part (partAt four j)) :=
    orderEmbOfFin_unique _ (fun a => mem_image.mpr ⟨a,mem_univ _,rfl⟩)
      (basis_spec (ordered four) j.isLt).2.1
  exact (congrFun h i).symm

theorem matrixAt {R : Type} [CommRing R] (x : R) (four : Bool) (j : Fin 15) :
    wedgeMatrix x (partAt four j) (partAt four j) =
      block x (code four j.val) (code four j.val) (exteriorSize four) := by
  ext a b
  simp only [wedgeMatrix,block,Matrix.of_apply,columnAt]

end Cycles

end Septic.HasseWitt
