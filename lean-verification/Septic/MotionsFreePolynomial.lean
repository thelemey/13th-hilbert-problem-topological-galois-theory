import Septic.MotionsGenerated

/-! Записка 61. §6. Моническая подстановка из заданных коэффициентов в аффинной карте. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

omit [Algebra k L] [IsScalarTower k L E] in
theorem free_polynomial {s : ℕ} (v : Fin s → E) (hv : ∀ g i, ρ g (v i) = v i)
    (hg : adjoin L (Set.range v) = ⊤) :
    ∃ P : E[X], P.Monic ∧ P.natDegree = s+1 ∧ P.coeff 0 = 0 ∧
      (∀ i : Fin s, P.coeff (i.val+1) = v i) ∧ adjoin L (Set.range P.coeff) = ⊤ ∧
      ∀ g, P.map (ρ g).toRingEquiv.toRingHom = P := by
  let c : Fin (s+1) → E := Fin.lastCases 1 v
  let a : Fin (s+2) → E := Fin.cases 0 c
  let q := (degreeLTEquiv E (s+2)).symm a
  let P := q.val
  have hc (i : Fin (s+2)) : P.coeff i.val = a i :=
    congrFun ((degreeLTEquiv E (s+2)).apply_symm_apply a) i
  have h0 : P.coeff 0 = 0 := by simpa [a] using hc 0
  have he (i : Fin (s+1)) : P.coeff (i.val+1) = c i := by simpa [a] using hc i.succ
  have hl : P.coeff (s+1) = 1 := by simpa [c] using he (Fin.last s)
  have he' (i : Fin s) : P.coeff (i.val+1) = v i := by simpa [c] using he i.castSucc
  have hd : P.natDegree ≤ s+1 := by
    by_cases hz : P = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp q.property))
  refine ⟨P,monic_of_natDegree_le_of_coeff_eq_one _ hd hl,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hl];exact one_ne_zero),h0,he',?_,
    fixed_coeff_iff.mpr ?_⟩
  · apply top_le_iff.mp
    rw [← hg]
    apply adjoin.mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,he' i⟩
  intro g l
  rcases l with _|l
  · rw [h0,map_zero]
  by_cases ht : l < s
  · rw [he' (⟨l,ht⟩ : Fin s),hv]
  by_cases hu : l = s
  · rw [hu,hl,map_one]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

end Septic.Motions
