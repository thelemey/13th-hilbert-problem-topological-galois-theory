import Septic.WildTheoremThree

/-! Записка 56. §5. Поле разложения одного многочлена над полем первого коэффициента. -/
namespace Septic.Wild
open Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω]
variable {a b c : Ω} {x : Label → Ω} [CharZero Ω] [IsAlgClosed Ω]

theorem axis_adjoin (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg K Ω = 3) (p : Polynomial K⟮a⟯) :
    let F := K⟮a⟯
    let D := adjoin F (p.rootSet Ω)
    let B := orientedBase K a b c x
    let E := B ⊔ D.restrictScalars K
    let L := labelField E x
    IsSplittingField F D p ∧ FiniteDimensional F D ∧ 0 < extensionDegree B E ∧
    E ⊓ (septicField K a b c x).restrictScalars K = B ∧
    ∃ π : A7 ≃* (L ≃ₐ[E] L), PermutesSeven π (labelIn E x) := by
  intro F D B E L
  letI : IsSplittingField F D p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain p)
  letI := IsSplittingField.finiteDimensional D p
  have ha : a ∈ B := coeff_le_oriented K a b c x (subset_adjoin K _ (Set.mem_range_self (0 : Fin 3)))
  have hb : F ≤ B := adjoin_simple_le_iff.mpr ha
  have hp : F ≤ K⟮a,b⟯ := adjoin_simple_le_iff.mpr (mem_adjoin_pair_left K a b)
  have he : D.restrictScalars K ≤ pairBase K a b := by
    intro z hz
    have hu : IsAlgebraic F z := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : D)).algHom D.val
    exact pair_algebraic.mpr (transport_algebraic (F:=K⟮a,b⟯) (RingHom.id Ω)
      (fun u => algebraic_mem_of (hp u.property)) hu)
  refine ⟨inferInstance,inferInstance,?_,axis_full hi hx ht he⟩
  letI : Finite (p.rootSet Ω) := (rootSet_finite p Ω).to_subtype
  letI : FiniteDimensional B (adjoin B (p.rootSet Ω)) := finiteDimensional_adjoin fun z hz =>
    (transport_algebraic (F:=B) (RingHom.id Ω) (fun u : F => algebraic_mem_of (hb u.property))
      (isAlgebraic_of_mem_rootSet hz)).isIntegral
  rw [show E = (adjoin B (p.rootSet Ω)).restrictScalars K by
    unfold E D
    rw [restrictScalars_adjoin_eq_sup,restrictScalars_adjoin_eq_sup,
      ← sup_assoc,sup_eq_left.mpr hb],degree_restrict]
  exact Module.finrank_pos

end Septic.Wild
