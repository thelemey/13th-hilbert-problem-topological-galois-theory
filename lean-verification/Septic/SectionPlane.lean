import Septic.DominantConstants
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Записка 61, §6, первый абзац. Пересечение с любым линейным подпространством.
Параметр r здесь равен n−1. Проективная размерность заданной плоскости равна r−d. -/
namespace Septic.LinearSection
open Dominant Polynomial Module
noncomputable section
variable {M : Type} [Field M] {r d : ℕ} {x : Fin (r+1) → M}

def represent (c : Fin d → M) : degreeLT M (d+1) :=
  (degreeLTEquiv M (d+1)).symm (Fin.cases 0 c)

theorem coefficients (c : Fin d → M) (i : Fin (d+1)) :
    (represent c).val.coeff i.val = Fin.cases 0 c i :=
  congrFun ((degreeLTEquiv M (d+1)).apply_symm_apply
    (fun j => Fin.cases (motive := fun _ => M) 0 c j)) i

theorem representative (x : Fin (r+1) → M) (c : Fin d → M) :
    ∃ P : M[X], P.natDegree ≤ d ∧ P.coeff 0 = 0 ∧
      (∀ j : Fin d, P.coeff (j.val+1) = c j) ∧
      labels x d c = differences (fun i => P.eval (x i)) := by
  let P := (represent c).val
  have hp : P.natDegree ≤ d := by
    by_cases hz : P = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr
      (mem_degreeLT.mp (represent c).property))
  have he (j : Fin d) : P.coeff (j.val+1) = c j := by
    simpa [P] using coefficients c j.succ
  refine ⟨P,hp,?_,he,?_⟩
  · simpa [P] using coefficients c 0
  · rw [← labels_eval x P hp]
    exact congrArg (labels x d) (funext he).symm

theorem injective (hi : Function.Injective x) (hd : d ≤ r) :
    Function.Injective (labels x d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨P,hp,_,he,hv⟩ := representative x c
  rw [hv] at hc
  have hz : P-C (P.eval (x 0)) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro i
      rw [eval_sub,eval_C]
      cases i using Fin.cases with
      | zero => exact sub_self _
      | succ i => exact congrFun hc i
    · rw [natDegree_sub_C,Fintype.card_fin];omega
  funext j
  rw [← he,sub_eq_zero.mp hz]
  simp

theorem dimension (hi : Function.Injective x) (hd : d ≤ r) :
    finrank M (LinearMap.range (labels x d)) = d := by
  rw [LinearMap.finrank_range_of_inj (injective hi hd),finrank_pi,Fintype.card_fin]

theorem meet (hi : Function.Injective x) (hd : d ≤ r) (W : Submodule M (Fin r → M))
    (hw : finrank M W = r-d+1) :
    ∃ P : M[X], P.natDegree ≤ d ∧ P.coeff 0 = 0 ∧
      differences (fun i => P.eval (x i)) ∈ W ∧ differences (fun i => P.eval (x i)) ≠ 0 := by
  let V := LinearMap.range (labels x d)
  have he := V.finrank_sup_add_finrank_inf_eq W
  have hv : finrank M V = d := dimension hi hd
  have hs := (V ⊔ W : Submodule M (Fin r → M)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hs
  have hn : V ⊓ W ≠ ⊥ := by
    intro hz
    rw [hz,finrank_bot] at he
    omega
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨c,hc⟩ := (show y ∈ V from hy.1)
  obtain ⟨P,hp,h₀,_,hP⟩ := representative x c
  exact ⟨P,hp,h₀,by rw [← hP,hc];exact hy.2,by rwa [← hP,hc]⟩

end
end Septic.LinearSection
