import Septic.PlacesCyclic

/-! Записка 59. §5. Стабильность поля рационального параметра и нормирования на нём. -/
namespace Septic.Places
open Finset Torus HasseWitt MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x : Fin n → Ω} {t : Ω}

def StableCoefficients (M : Type) [Field M] [Algebra M Ω] (σ : Ω ≃+* Ω) : Prop :=
  ∀ c : M, σ (algebraMap M Ω c) ∈ Set.range (algebraMap M Ω)

theorem input_mem (M : Type) [Field M] [Algebra M Ω] (t : Ω) : t ∈ generated M ![t] :=
  subset_adjoin M _ (Set.mem_range_self (0 : Fin 1))

theorem input_fixed (σ : Ω ≃+* Ω) (hσ : σ t = t) (i : Fin 1) :
    σ (![t] i) = ![t] i := by
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact hσ

theorem input_stable {σ : Ω ≃+* Ω} (hs : StableCoefficients M σ) (hσ : σ t = t)
    {z : Ω} (hz : z ∈ generated M ![t]) : σ z ∈ generated M ![t] := by
  change z ∈ adjoin M (Set.range ![t]) at hz
  induction hz using adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    rw [input_fixed σ hσ i]
    exact subset_adjoin M _ (Set.mem_range_self i)
  | algebraMap a =>
    obtain ⟨b,hb⟩ := hs a
    rw [← hb]
    exact (generated M ![t]).algebraMap_mem b
  | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
  | inv z _ hz => rw [map_inv₀]; exact inv_mem hz
  | mul z w _ _ hz hw => rw [map_mul]; exact mul_mem hz hw

theorem coeff_stable (hc : ConstantUnits M V) (hn : t ≠ 0) (ht : Reduces V t 0)
    {σ : Ω ≃+* Ω} (hs : StableCoefficients M σ) (hσ : σ t = t)
    (a : generated M ![t]) :
    ∃ b : generated M ![t], σ a.val = b.val ∧ V.valuation b.val = V.valuation a.val := by
  refine ⟨⟨_,input_stable hs hσ a.property⟩,rfl,?_⟩
  apply generated_invariant hc (single_nonzero hn) (single_injective hn ht) σ _
    (input_fixed σ hσ) a.property
  intro c h
  obtain ⟨b,he⟩ := hs c
  rw [← he]
  exact hc b (fun e => (map_ne_zero σ).mpr ((map_ne_zero _).mpr h)
    (he.symm.trans (by rw [e,map_zero])))

end Septic.Places
