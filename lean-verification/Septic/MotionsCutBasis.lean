import Septic.MotionsKeepBasis

/-! Записка 61. §6. Выделение базиса из коэффициентов с одной предписанной функцией сечения. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {L E : Type} [Field L] [Field E] [Algebra L E] {n : ℕ} {P : E[X]}
    {x : Fin n → E} {i j : Fin n}

theorem finite_coefficients (P : E[X]) : (Set.range P.coeff).Finite := by
  apply (((Finset.range (P.natDegree+1)).finite_toSet.image P.coeff).insert 0).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi : P.natDegree < i
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt hi)
  exact Or.inr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

theorem cut_basis {a : E} (ht : Transcendental L a)
    (hg : adjoin L (Set.range P.coeff) = ⊤) :
    ∃ (S : Set E) (_ : Finite S), S ⊆ Set.range P.coeff ∧
      #S + 1 = Algebra.trdeg L E ∧
      AlgebraicIndependent L (Sum.elim ![a] (Subtype.val : S → E)) := by
  let T := insert a (Set.range P.coeff)
  have he : adjoin L T = ⊤ :=
    top_le_iff.mp (hg ▸ adjoin.mono L _ T (Set.subset_insert _ _))
  letI : Algebra.IsAlgebraic (Algebra.adjoin L T) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp (by
      rw [he]
      exact ⟨fun z => isAlgebraic_algebraMap (A:=E) (⟨z,by trivial⟩ : (⊤ : IntermediateField L E))⟩)
  have ha : AlgebraicIndepOn L id ({a} : Set E) := by
    have hh := (algebraicIndependent_iff_transcendental.mpr ht).to_subtype_range
    rw [show Set.range ![a] = {a} by
      ext z
      constructor
      · rintro ⟨i,rfl⟩;fin_cases i;rfl
      · rintro rfl;exact ⟨0,rfl⟩] at hh
    exact hh
  obtain ⟨U,hu,hl,hb⟩ := exists_isTranscendenceBasis_between {a} T
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) ha
  let S := U \ {a}
  have hs : S ⊆ Set.range P.coeff := fun b h => (hl h.1).resolve_left h.2
  have hm : a ∈ U := hu rfl
  have hn : a ∉ S := fun h => h.2 rfl
  refine ⟨S,Set.finite_coe_iff.mpr ((finite_coefficients P).subset hs),hs,?_,?_⟩
  · rw [← mk_insert hn,show insert a S = U from Set.insert_diff_self_of_mem hm]
    exact hb.cardinalMk_eq_trdeg
  let i : Fin 1 ⊕ S → U := Sum.elim (fun _ => ⟨a,hm⟩) (fun b => ⟨b.val,b.property.1⟩)
  have hi : Function.Injective i := by
    rintro (p|b) (q|c) h
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (c.property.2 (congrArg Subtype.val h.symm)).elim
    · exact (b.property.2 (congrArg Subtype.val h)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : U → E) h))
  have hi' : Sum.elim ![a] (Subtype.val : S → E) = Subtype.val ∘ i := by
    funext j
    cases j with
    | inl l => fin_cases l;rfl
    | inr l => rfl
  rw [hi']
  exact hb.1.comp i hi

end Septic.Motions
