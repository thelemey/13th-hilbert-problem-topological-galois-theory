import Septic.HasseCompletion

/-! Записка 55. §4. Дополнительный минор как линейный функционал на клиньях. Постоянная строка снимает зависимость от представителей. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open Matrix

def patchRows {α : Type} (b : Label → α) : (four : Bool) → (Positions four → α) → Label → α
  | false, v => vecCons (b 0) (vecCons (b 1) (vecCons (b 2) (vecCons (b 3) (vecCons (b 4) v))))
  | true, v => vecCons (b 0) (vecCons (b 1) (vecCons (b 2) v))

theorem patch_tail {α : Type} (b : Label → α) (v : Positions four → α) (a : Positions four) :
    patchRows b four v (tail four a) = v a := by
  cases four <;> fin_cases a <;> rfl

theorem patch_head {α : Type} (b : Label → α) (v : Positions four → α) (i : Label)
    (hi : i.val < 7 - exteriorSize four) : patchRows b four v i = b i := by
  cases four <;> fin_cases i <;> first | rfl | exact absurd hi (by decide)

theorem head_or_tail (four : Bool) (i : Label) :
    i.val < 7 - exteriorSize four ∨ ∃ a : Positions four, i = tail four a := by
  by_cases hi : i.val < 7 - exteriorSize four
  · exact .inl hi
  refine .inr ⟨⟨i.val-(7-exteriorSize four),by omega⟩,?_⟩
  apply Fin.ext
  change i.val = 7 - exteriorSize four + (i.val-(7-exteriorSize four))
  omega

theorem patch_zero {α : Type} (b : Label → α) (v : Positions four → α) :
    patchRows b four v 0 = b 0 := patch_head b v 0 (by cases four <;> decide)

noncomputable def curried (F : (Label → k) [⋀^Label]→ₗ[k] k) (b : Label → Label → k) : (four : Bool) → TestForm k four
  | false => ((((F.curryLeft (b 0)).curryLeft (b 1)).curryLeft
      (b 2)).curryLeft (b 3)).curryLeft (b 4)
  | true => ((F.curryLeft (b 0)).curryLeft (b 1)).curryLeft (b 2)

theorem curried_apply (F : (Label → k) [⋀^Label]→ₗ[k] k) (b : Label → Label → k)
    (v : Positions four → Label → k) :
    curried F b four v = F (patchRows b four v) := by
  cases four <;> rfl

noncomputable def patched (b : Label → Label → k) (four : Bool) :=
  curried (@detRowAlternating Label _ _ k (inferInstance : CommRing k)) b four

theorem patched_apply (b : Label → Label → k) (v : Positions four → Label → k) :
    patched b four v = (of (patchRows b four v)).det := by
  rw [patched,curried_apply]
  have he {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → ι → k) :
      (@detRowAlternating ι _ _ k (inferInstance : CommRing k)) B = (of B).det := rfl
  exact he (patchRows b four v)

theorem patched_constants (b : Label → Label → k) (hb : ∀ i, b 0 i = 1) (four : Bool) :
    IgnoresConstants (patched b four) := by
  intro c v
  rw [patched_apply,patched_apply]
  apply det_eq_of_forall_row_eq_smul_add_const (patchRows (fun _ => 0) four c) 0 (patch_zero _ _)
  intro i j
  simp only [of_apply,patch_zero,hb,mul_one]
  rcases head_or_tail four i with hi|⟨a,rfl⟩
  · rw [patch_head _ _ _ hi,patch_head _ _ _ hi,patch_head _ _ _ hi,add_zero]
  simp only [patch_tail,add_comm]


end Wedges

end Septic.HasseWitt
