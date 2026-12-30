import Septic.Composite

/-! Записка 62. §8. Точное равенство степеней композита и поля коэффициентов. -/
namespace Septic.QuarticMotion
open IntermediateField Module
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    {L : IntermediateField K M} {s : Set M}

theorem degree_identity [IsGalois K L] [FiniteDimensional K L]
    [FiniteDimensional K (adjoin K s)] (h : adjoin K s ⊓ L = ⊥) :
    FiniteDimensional L (adjoin L s) ∧ finrank L (adjoin L s) = finrank K (adjoin K s) := by
  let E := adjoin K s
  let G := composite L E
  obtain ⟨e,_⟩ := base_change_equiv (toComposite L E) (composite_generated L E)
    (composite_intersection L E h)
  letI : IsGalois E G := isGalois_composite L E
  letI : Finite (G ≃ₐ[E] G) := Finite.of_injective e e.injective
  letI := IsGalois.finiteDimensional_of_finite E G
  have he : finrank E G = finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank,← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr e.toEquiv
  have hg : (adjoin L s).restrictScalars K = G.restrictScalars K := by
    change _ = (adjoin E (L : Set M)).restrictScalars K
    rw [restrictScalars_adjoin_eq_sup,restrictScalars_adjoin_eq_sup,adjoin_self,sup_comm]
  have hd : finrank L (adjoin L s) = finrank K E := by
    apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R:=K) (M:=L))
    rw [finrank_mul_finrank,Nat.mul_comm,← he,finrank_mul_finrank]
    exact congrArg (fun T : IntermediateField K M => finrank K T) hg
  exact ⟨Module.finite_of_finrank_pos (hd.symm ▸ finrank_pos),hd⟩

end Septic.QuarticMotion
