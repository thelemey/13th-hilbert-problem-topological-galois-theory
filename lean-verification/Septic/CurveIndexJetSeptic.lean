import Septic.CurveIndexJetLabel
import Septic.CurveIndexJetDominance

/-! Записка 04. §7, лемма 4. Теорема Бертини на карте w = 1 и доминирование над полем второй проекции. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open MvPolynomial Motions IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k E I : Type} [Field k] [Field E] [Algebra k E] [Fintype I] [DecidableEq I]
    {z : Label → E} {α β γ : E} {a : I → E} {d : ℕ}

theorem septic_bertini [IsAlgClosed k] [CharZero E]
    (R : A7 →* Matrix I I k) (m : ℕ) (hd : d ≤ 2)
    (hz : RootLabels α β γ z) (hi : AlgebraicIndependent k ![α,β,γ]) (ha : a ≠ 0) :
    ∃ (n : ℕ) (u : Fin n → I → MvPolynomial (Option Label) k), JetSpans labelAction R (m+6) u ∧
    ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : Algebra k M) (_ : IsScalarTower k E M)
      (A : Fin d × Fin n → M) (b : Fin n),
      Through A (fun i => jetEval (u i) (jetLabels z) a) ∧ AlgebraicIndependent k A ∧
      AlgebraicIndependent E (offColumn A b) ∧ adjoin E (Set.range (offColumn A b)) = ⊤ ∧
      (∀ (D : IntermediateField k E) [Algebra D M],
        (∀ z, algebraMap D M z = algebraMap E M (algebraMap D E z)) →
        AlgebraicIndependent D ![α,β,γ] → AlgebraicIndependent D A) ∧
      ∀ (L : Type) [Field L] [Algebra (adjoin k (Set.range A)) L]
        [Algebra.IsAlgebraic (adjoin k (Set.range A)) L],
        IsField (M ⊗[adjoin k (Set.range A)] L) := by
  obtain ⟨n,u,hs⟩ := jet_basis labelAction R (m+6)
  have hw (g) : labelAction g none = none := rfl
  have hx : jetLabels z none = 1 := rfl
  obtain ⟨M,_,_,_,_,A,b,hb,hu,hA,ho,hm,_,hl⟩ :=
    jet_complete hs hw hx (label_action_free hz.inj) ha label_action_perm hz hi hd
  refine ⟨n,u,hs,M,_,_,_,inferInstance,A,b,hu,hA,ho,hm,?_,hl⟩
  intro D _ he hD
  exact jet_dominance hs hw hx (label_action_free hz.inj) ha label_action_perm hz D hD hd he hu hb ho

end Septic.CurveIndex
