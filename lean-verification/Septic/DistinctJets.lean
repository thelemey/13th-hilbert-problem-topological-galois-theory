import Septic.GenericJets

/-! Записка 47. Условия на значения и производные можно дополнить
всеми попарными различиями значений. -/
namespace Septic
open MvPolynomial Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {w : Label → M}

abbrev OrderedPair := {ij : Label × Label // ij.1 ≠ ij.2}

noncomputable def distinctFactor (M : Type) [Field M] :
    MvPolynomial (Label ⊕ Label) M :=
  ∏ ij : OrderedPair, (X (.inl ij.val.1) - X (.inl ij.val.2))

theorem distinctFactor_ne (M : Type) [Field M] : distinctFactor M ≠ 0 := by
  unfold distinctFactor
  apply prod_ne_zero_iff.mpr
  intro ij _
  exact sub_ne_zero.mpr (X_injective.ne (fun he => ij.property (Sum.inl.inj he)))

theorem distinct_eval (d : Derivation k M M) (h : eval (curveJet d w) (distinctFactor M) ≠ 0) :
    Function.Injective w := by
  rw [distinctFactor,map_prod] at h
  intro i j he
  by_contra hn
  have hh := prod_ne_zero_iff.mp h (⟨(i,j),hn⟩ : OrderedPair) (mem_univ _)
  exact hh (by simp [curveJet,he])

theorem distinct_jets [Infinite k] (d : Derivation k M M) (hw : Function.Injective w)
    (hd : ∀ i, d (w i) ≠ 0) {F : MvPolynomial (Label ⊕ Label) M} (hF : F ≠ 0) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧ Function.Injective (polynomialLabels P w) ∧
      eval (curveJet d (polynomialLabels P w)) F ≠ 0 := by
  obtain ⟨P,hP,h⟩ := generic_jets d hw hd (mul_ne_zero (distinctFactor_ne M) hF)
  rw [map_mul] at h
  exact ⟨P,hP,distinct_eval d (left_ne_zero_of_mul h),right_ne_zero_of_mul h⟩

end Septic
