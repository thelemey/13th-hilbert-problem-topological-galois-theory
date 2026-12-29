import Septic.HasseHodge

/-! Записка 55. §4. Дополнение показателей до чётной перестановки с нулём на первом месте. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open MulAction

def tail (four : Bool) (a : Positions four) : Label :=
  ⟨7 - exteriorSize four + a.val,by
    have hh : exteriorSize four ≤ 4 := by cases four <;> decide
    have := a.isLt
    change a.val < exteriorSize four at this
    omega⟩

theorem tail_injective (four : Bool) : Function.Injective (tail four) := by
  intro i j h
  have he := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel he)

theorem tail_ne (a : Positions four) : tail four a ≠ 0 := by
  have hh : exteriorSize four ≤ 4 := by cases four <;> decide
  exact Fin.ne_of_val_ne (by simp only [tail,Fin.val_zero];omega)

def slotLabel (I : Parts four) (a : Positions four) : Label :=
  ⟨part I a, Nat.lt_succ_of_le (mem_Icc.mp (pick I a).property).2⟩

theorem slotLabel_ne (I : Parts four) (a : Positions four) : slotLabel I a ≠ 0 :=
  Fin.ne_of_val_ne (Nat.ne_of_gt (mem_Icc.mp (pick I a).property).1)

theorem even_completion (I : Parts four) :
    ∃ g : Perm Label, g.sign = 1 ∧ g 0 = 0 ∧ ∀ a, g (tail four a) = slotLabel I a := by
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label (exteriorSize four + 1) :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by cases four <;> simp [Label,exteriorSize]) (Nat.sub_le _ _)
  let u : Fin (exteriorSize four + 1) ↪ Label :=
    ⟨Fin.cons 0 (tail four), Fin.cons_injective_of_injective
      (by rintro ⟨a,ha⟩;exact tail_ne a ha) (tail_injective four)⟩
  let v : Fin (exteriorSize four + 1) ↪ Label :=
    ⟨Fin.cons 0 (slotLabel I),Fin.cons_injective_of_injective
      (by rintro ⟨a,ha⟩;exact slotLabel_ne I a ha)
      (fun _ _ h => (part I).injective (congrArg Fin.val h))⟩
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq A7 u v
  refine ⟨g.val,Perm.mem_alternatingGroup.mp g.property,DFunLike.congr_fun hg 0,fun a => ?_⟩
  exact DFunLike.congr_fun hg a.succ

noncomputable def completion (I : Parts four) := (even_completion I).choose

theorem completion_spec (I : Parts four) :
    (completion I).sign = 1 ∧ completion I 0 = 0 ∧
      ∀ a, completion I (tail four a) = slotLabel I a :=
  (even_completion I).choose_spec


end Wedges

end Septic.HasseWitt
