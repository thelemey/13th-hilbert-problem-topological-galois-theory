import Septic.Triples
import Mathlib.Tactic.FinCases

/-! Записка 62. §6. Перестановка упорядоченных четвёрок с фиксированным действием на остальных метках. -/
namespace Septic.QuarticMotion
open Equiv Finset
open scoped Classical
variable {M : Type} [Field M] {s t : Fin 4 ↪ Label} {y : Label → M}

theorem move_four (s t : Fin 4 ↪ Label) : ∃ g : Perm Label, ∀ i, g (s i) = t i := by
  letI := Perm.isMultiplyPretransitive Label 4
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Perm Label) s t
  exact ⟨g,fun i => Function.Embedding.ext_iff.mp hg i⟩

theorem move_three {i j k : Fin 4} (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
    ∃ g : Perm (Fin 4), g i = 1 ∧ g j = 2 ∧ g k = 3 := by
  let x : Fin 3 ↪ Fin 4 := ⟨![i,j,k],by
    intro l m
    fin_cases l <;> fin_cases m <;> simp [hi,hj,hk,Ne.symm hi,Ne.symm hj,Ne.symm hk]⟩
  let y : Fin 3 ↪ Fin 4 := ⟨![1,2,3],by decide⟩
  letI := Perm.isMultiplyPretransitive (Fin 4) 3
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Perm (Fin 4)) x y
  exact ⟨g,Function.Embedding.ext_iff.mp hg 0,Function.Embedding.ext_iff.mp hg 1,Function.Embedding.ext_iff.mp hg 2⟩

theorem four_moves (s t : Fin 4 ↪ Label) :
    ∃ g : Perm Label, ∀ τ : Perm (Fin 4), ∃ σ : Perm Label,
      (∀ i, σ (s i) = t (τ i)) ∧ ∀ l ∉ Set.range s, σ l = g l := by
  obtain ⟨g,hg⟩ := move_four s t
  let e := Equiv.ofInjective s s.injective
  refine ⟨g,fun τ => ⟨(τ.extendDomain e).trans g,?_,?_⟩⟩
  · intro i
    change g (τ.extendDomain e (e i)) = t (τ i)
    rw [Perm.extendDomain_apply_image]
    exact hg _
  intro l hl
  change g (τ.extendDomain e l) = _
  rw [Perm.extendDomain_apply_not_subtype _ _ hl]

end Septic.QuarticMotion
