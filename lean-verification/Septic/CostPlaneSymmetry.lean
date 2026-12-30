import Septic.CostPlaneExists

/-! Записка 60. §4. Одновременные перестановки строк и столбцов, сохраняющие специальную матрицу. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

def columnPerm (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  (finSuccEquiv m).trans ((Equiv.optionCongr p).trans (finSuccEquiv m).symm)

def rowPerm (e : Fin m ⊕ Fin r ≃ Fin n) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  e.symm.trans ((Equiv.sumCongr p (Equiv.refl _)).trans e)

def entryPerm (e : Fin m ⊕ Fin r ≃ Fin n) (p : Equiv.Perm (Fin m)) :=
  Equiv.prodCongr (rowPerm e p) (columnPerm p)

@[simp] theorem column_zero (p : Equiv.Perm (Fin m)) : columnPerm p 0 = 0 := by
  simp [columnPerm]

@[simp] theorem column_succ (p : Equiv.Perm (Fin m)) (i : Fin m) :
    columnPerm p i.succ = (p i).succ := by simp [columnPerm]

theorem pivot_row (e : Fin m ⊕ Fin r ≃ Fin n) (p : Equiv.Perm (Fin m)) (i : Fin n) :
    pivot e (rowPerm e p i) = columnPerm p (pivot e i) := by
  obtain ⟨i|i,rfl⟩ := e.surjective i <;> simp [pivot,rowPerm]

theorem special_fixed (k : Type) [Field k] (e : Fin m ⊕ Fin r ≃ Fin n)
    (p : Equiv.Perm (Fin m)) (u) : specialPlane k e (entryPerm e p u) = specialPlane k e u := by
  simp [specialPlane,entryPerm,pivot_row]

theorem entry_fixed (e : Fin m ⊕ Fin r ≃ Fin n) (p : Equiv.Perm (Fin m)) (i : Fin r) :
    entryPerm e p (e (.inr i),0) = (e (.inr i),0) := by
  simp [entryPerm,rowPerm]

theorem PlaneSol.move {k : Type} [Field k] [Algebra k M] {σ : M ≃ₐ[k] M}
    {p : Equiv.Perm (Fin m)} (h : PlaneSol A t)
    (hs : ∀ i, σ (A i) = A (entryPerm e p i)) :
    ∃ s, PlaneSol A s ∧ ∀ i : Fin m, s (p i).succ = σ (t i.succ) := by
  let s := σ ∘ t ∘ (columnPerm p).symm
  have he (l) : s (columnPerm p l) = σ (t l) := by simp [s]
  have h₀ := he 0
  rw [column_zero,h.1,map_one] at h₀
  have hm (i) : σ (plane A t i) = plane A s (rowPerm e p i) := by
    unfold plane
    rw [map_sum,← Equiv.sum_comp (columnPerm p) (fun l => A (rowPerm e p i,l)*s l)]
    exact sum_congr rfl fun j _ => by rw [he,map_mul,hs]; rfl
  refine ⟨s,⟨h₀,fun j => ?_⟩,fun i => by rw [← column_succ,he]⟩
  have hh := congrArg σ (h.2 j)
  simp only [map_sum,map_pow,hm,map_zero] at hh
  exact (Equiv.sum_comp (rowPerm e p) (fun i => plane A s i ^ (j.val+1))).symm.trans hh

end Septic.Cost
