import Septic.TorusUpper
import Septic.RadicalDegree

/-! Записка 57. §3. Явная замена базы для произвольного списка шагов после неё. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable [CharZero Ω]

open Descent

def AfterDegree (K L : IntermediateField k Ω) (d : ℕ) (u : List ℕ) : Prop :=
  ∃ E, K ≤ E ∧ 0 < extensionDegree K E ∧ extensionDegree K E ≤ d ∧ Dominates E L u

include hi hy

theorem auxiliary_upper (u : List ℕ) :
    AfterDegree (generated k x) (generated k y) (2^(n-u.sum)) u := by
  let K := generated k x
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show n-u.sum ≤ (univ : Finset (Fin n)).card by simp)
  let A := adjoin K (y '' (s : Set (Fin n)))
  let E := A.restrictScalars k
  have he : K ≤ E := fun a ha => A.algebraMap_mem (⟨a,ha⟩ : K)
  obtain ⟨hf,hu⟩ := radical_bound_finset (F:=K) (a:=inside k x) (x:=y) hy s
  rw [hs] at hu
  have hc : (univ \ s).card ≤ u.sum := by
    rw [card_sdiff_of_subset (subset_univ _),hs,card_univ,Fintype.card_fin]
    omega
  obtain ⟨F,hr,hh⟩ := distribute hi hy (E:=E) (fun i => he (inside k x i).property)
    (univ \ s) u hc
  refine ⟨E,he,?_,?_,F,hr,adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i => ?_)⟩
  · rw [show E = A.restrictScalars k from rfl,degree_restrict]
    exact Module.finrank_pos
  · rw [show E = A.restrictScalars k from rfl,degree_restrict]
    exact hu
  by_cases his : i ∈ s
  · exact hr.le (show y i ∈ A from subset_adjoin K _ ⟨i,his,rfl⟩)
  exact hh i (mem_sdiff.mpr ⟨mem_univ i,his⟩)

end Septic.Torus
