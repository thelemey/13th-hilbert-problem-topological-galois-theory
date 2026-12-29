import Septic.WildStep

/-! Записка 56. §§1, 4. Индукция для каждого конечного отрезка башни, с оценкой общей степени. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω C M N : Type} [Field K] [Field Ω] [Field C] [Field M] [Field N]
    [Algebra K Ω] [Algebra C M] [Algebra C N]
    {j : M →+* Ω} {σ : A7 →* (M ≃ₐ[C] M)} {E : IntermediateField K Ω}
    {a b c l : Ω} {x : Label → Ω} {S : Set Ω}
variable {y d : ℕ → Ω} {n : ℕ}

noncomputable def stage (E : IntermediateField K Ω) (y : ℕ → Ω) : ℕ → IntermediateField K Ω
  | 0 => E
  | n+1 => enlarge (stage E y n) (y (n+1))

theorem below_stage (E : IntermediateField K Ω) (y : ℕ → Ω) (n : ℕ) :
    E ≤ stage E y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_enlarge _ _)

theorem at_stage (h : y 0 ∈ E) (n : ℕ) : y n ∈ stage E y n := by
  cases n with
  | zero => exact h
  | succ n => exact mem_enlarge _ _

theorem degree_self (E : IntermediateField K Ω) : extensionDegree E E = 1 := by
  have he : adjoin E (E : Set Ω) = ⊥ :=
    eq_bot_iff.mpr (adjoin_le_iff.mpr fun a ha =>
      (⊥ : IntermediateField E Ω).algebraMap_mem (⟨a,ha⟩ : E))
  rw [extensionDegree,he,IntermediateField.finrank_bot]

variable (h : Ready E x l S (y 0)) (hy : y 0 ∈ E)
    (hs : S ⊆ (E : Set Ω)) (hd : ∀ i < n, d i ∈ S)
    (he : ∀ i < n, y (i+1)^17-y (i+1) = y i + d i)
include h hy hs hd he

theorem tower :
    Ready (stage E y n) x l S (y n) ∧ extensionDegree E (stage E y n) = 17^n ∧
    ∀ i < n, extensionDegree (stage E y i) (stage E y (i+1)) = 17 := by
  induction n with
  | zero => exact ⟨h,by rw [stage,degree_self,pow_zero],fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨hm,hr,hf⟩ := ih (fun i hi => hd i (by omega)) (fun i hi => he i (by omega))
    have hu := hd n (by omega)
    have hq : y n + d n ∈ stage E y n :=
      add_mem (at_stage hy n) (below_stage E y n (hs hu))
    obtain ⟨ht,hv⟩ := (hm.shift hu).step hq (he n (by omega))
    refine ⟨hv,?_,fun i hi => ?_⟩
    · rw [stage,← degree_mul (below_stage E y n) (le_enlarge _ _),hr,ht,pow_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
    · exact hf i hl
    exact ht

theorem all_stages [CharZero Ω] [IsAlgClosed Ω] (hx : RootLabels a b c x)
    (hb : orientedBase K a b c x ≤ E) (hl : l ∈ E) :
    (∀ i ≤ n, Conclusion a b c x (stage E y i) l ∧
      extensionDegree E (stage E y i) = 17^i) ∧
    ∀ i < n, extensionDegree (stage E y i) (stage E y (i+1)) = 17 := by
  refine ⟨fun i hi => ?_,(tower h hy hs hd he).2.2⟩
  obtain ⟨hm,hr,_⟩ := tower (n:=i) h hy hs (d:=d)
    (fun j hj => hd j (by omega)) (fun j hj => he j (by omega))
  exact ⟨hm.conclusion hx (hb.trans (below_stage E y i)) (below_stage E y i hl),hr⟩

end Septic.Wild
