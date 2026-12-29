import Septic.NinetySemilinear

/-! Записка 52. Усреднение с переменным коэффициентом и независимость автоморфизмов. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable (ρ : (M ≃ₐ[k⟮s⟯] M) →* Matrix ι ι k)
variable [Fintype (M ≃ₐ[k⟮s⟯] M)]

theorem independent_aut (a : (M ≃ₐ[k⟮s⟯] M) → M)
    (h : ∀ t : M, ∑ g, a g * g t = 0) : ∀ g, a g = 0 := by
  have hi : LinearIndependent M (fun g : M ≃ₐ[k⟮s⟯] M => (g : M → M)) :=
    (linearIndependent_monoidHom M M).comp
      (fun g : M ≃ₐ[k⟮s⟯] M => g.toAlgHom.toRingHom.toMonoidHom)
      (fun _ _ he => AlgEquiv.ext fun x => DFunLike.congr_fun he x)
  apply Fintype.linearIndependent_iff.mp hi a
  funext t
  rw [Finset.sum_apply]
  simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h t

noncomputable def average (t : M) (u : ι → M) : ι → M :=
  ∑ g : M ≃ₐ[k⟮s⟯] M, g t • act ρ g u

omit [Fintype (M ≃ₐ[k⟮s⟯] M)] in
theorem act_sum (g : M ≃ₐ[k⟮s⟯] M) {α : Type} (S : Finset α) (f : α → ι → M) :
    act ρ g (∑ i ∈ S, f i) = ∑ i ∈ S, act ρ g (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact (descended ρ).zero_mem g
  | @insert i T hi ih => rw [sum_insert hi,sum_insert hi,act_add,ih]

theorem average_mem (t : M) (u : ι → M) : average ρ t u ∈ descended ρ := by
  intro g
  unfold average
  rw [act_sum]
  simp only [act_scale,← act_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun p : M ≃ₐ[k⟮s⟯] M => p t • act ρ p u)

noncomputable def det_column (A : Matrix ι ι M) (j : ι) : (ι → M) →ₗ[M] M where
  toFun v := (A.updateCol j v).det
  map_add' := det_updateCol_add A j
  map_smul' := det_updateCol_smul A j

theorem average_nonzero (ha : A.det ≠ 0) (j : ι) :
    ∃ t, (A.updateCol j (average ρ t (A.col j))).det ≠ 0 := by
  by_contra! h
  have hh (t : M) :
      ∑ g : M ≃ₐ[k⟮s⟯] M, det_column A j (act ρ g (A.col j)) * g t = 0 := by
    have hh : det_column A j (average ρ t (A.col j)) = 0 := h t
    rw [average,map_sum] at hh
    simpa only [map_smul,smul_eq_mul,mul_comm] using hh
  have hz := independent_aut _ hh 1
  rw [act_one] at hz
  change (A.updateCol j fun i => A i j).det = 0 at hz
  exact ha ((congrArg Matrix.det (updateCol_eq_self A j)).symm.trans hz)

end Septic.Ninety
