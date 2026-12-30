import Septic.MotionsSpecializePoly

/-! Записка 61. §6. Специализация уменьшает аффинный ранг и теряет не более одного относительного параметра. -/
namespace Septic.Motions
open IntermediateField Polynomial IsLocalRing Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {V : ValuationSubring E} {Q : (Resid V)[X]} {n : ℕ} {x : Fin n → L} {i j : Fin n}

variable [Algebra L (Resid V)]

theorem specialize_dimension {S : Set E} {w : S → Resid V} (hs : S ⊆ Set.range P.coeff)
    (ht : #S + 1 = Algebra.trdeg L E)
    (hr : ∀ i, Reduces V (P.coeff i) (Q.coeff i))
    (hw : ∀ i : S, Reduces V i.val (w i)) (hi : AlgebraicIndependent L w) :
    Algebra.trdeg L E ≤ Algebra.trdeg L (adjoin L (Set.range Q.coeff)) + 1 := by
  let D := adjoin L (Set.range Q.coeff)
  have he (i : S) : w i ∈ D := by
    obtain ⟨l,hl⟩ := hs i.property
    have hh := hr l
    rw [hl] at hh
    exact subset_adjoin L _ ⟨l,hh.unique (hw i)⟩
  let z (i : S) : D := ⟨w i,he i⟩
  have hh : AlgebraicIndependent L z := AlgebraicIndependent.of_comp D.val hi
  rw [← ht]
  exact add_le_add hh.cardinalMk_le_trdeg le_rfl

variable [Algebra k (Resid V)]

omit [Algebra k L] [IsScalarTower k L E] in
theorem specialize_chart (hd : Q.natDegree = P.natDegree)
    (hr : ∀ i, Reduces V (P.coeff i) (Q.coeff i))
    (hk : ∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c))
    (hl : ∀ c, Reduces V (algebraMap L E c) (algebraMap L (Resid V) c)) {t : E}
    (ht : t ∈ adjoin k (Set.range (normed (values (algebraMap L E ∘ x) P) i j)))
    (hn : t ≠ 0) (hz : Reduces V t 0)
    {b : Resid V} (hb : b ≠ 0)
    (he : Reduces V (values (algebraMap L E ∘ x) P j - values (algebraMap L E ∘ x) P i) b) :
    values (algebraMap L (Resid V) ∘ x) Q j ≠ values (algebraMap L (Resid V) ∘ x) Q i ∧
    affRank k (values (algebraMap L (Resid V) ∘ x) Q) i j <
      affRank k (values (algebraMap L E ∘ x) P) i j := by
  have hv (l) := specialize_value hd hr (hl (x l))
  have hj := (hv j).sub (hv i)
  have hu := (hj.unique he).symm ▸ hb
  refine ⟨sub_ne_zero.mp hu,drop_coordinates hk (fun l => ?_) ht hn hz⟩
  exact ((hv l).sub (hv i)).div hj hu

end Septic.Motions
