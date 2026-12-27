import Septic.DeterminantOrder

/-! Записка 45. Выбор базиса строк над полем констант,
начинающегося с базиса ядра вычисления на слое. -/
namespace Septic
open Module
variable {F ι : Type} [Field F] [Fintype ι] {n : ℕ}

theorem extend_kernel_rows (D : Submodule F (Fin n → F)) (m : ℕ)
    (hl : finrank F D ≤ m) (hr : m ≤ n) :
    ∃ B : Fin m → (Fin n → F), LinearIndependent F B ∧
      ∀ i, i.val < finrank F D → B i ∈ D := by
  induction m,hl using Nat.le_induction with
  | base =>
    let B := finBasis F D
    exact ⟨D.subtype ∘ B,B.linearIndependent.map' D.subtype (Submodule.ker_subtype _),
      fun i _ => (B i).property⟩
  | succ m hm ih =>
    obtain ⟨B,hB,hb⟩ := ih (by omega)
    have hh : m < finrank F (Fin n → F) := by rw [finrank_pi,Fintype.card_fin];omega
    obtain ⟨a,ha⟩ := exists_linearIndependent_snoc_of_lt_finrank hB hh
    refine ⟨Fin.snoc B a,ha,fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Nat.not_lt.mpr hm]
    · rw [Fin.snoc_castSucc]
      exact hb j

theorem kernel_rows (L : (Fin n → F) →ₗ[F] (ι → F)) :
    ∃ (Q : Matrix (Fin n) (Fin n) F) (m : ℕ), Q.det ≠ 0 ∧ m ≤ n ∧
      n ≤ m + Fintype.card ι ∧ ∀ i : Fin n, i.val < m → L (Q i) = 0 := by
  have he := L.finrank_range_add_finrank_ker
  have hr := (LinearMap.range L).finrank_le
  rw [finrank_pi,Fintype.card_fin] at he
  rw [finrank_pi] at hr
  obtain ⟨B,hB,hb⟩ := extend_kernel_rows (LinearMap.ker L) n (by omega) le_rfl
  let Q : Matrix (Fin n) (Fin n) F := Matrix.of B
  have hu : IsUnit Q := Matrix.linearIndependent_rows_iff_isUnit.mp hB
  exact ⟨Q,finrank F (LinearMap.ker L),((Matrix.isUnit_iff_isUnit_det Q).mp hu).ne_zero,
    by omega,by omega,fun i hi => hb i hi⟩

end Septic
