import Septic.MotionsCutStep
import Septic.MotionsShrink
import Septic.MotionsInvariantChart

/-! Записка 61. §6. Шаг снижения ранга, допускающий повторение с той же группой и тем же полем корней. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

set_option maxHeartbeats 1500000 in
theorem Family.cycle [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite G]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (hL : (⊤ : IntermediateField k L).FG)
    (h : Family k n m f) (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hs : ∀ g l, ∃ u, σ g (x l) = x u)
    (hp : 0 < P.natDegree) (hl : P.natDegree+1 < n)
    (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤)
    (hρ : ∀ s l, ρ s (algebraMap L E l) = algebraMap L E (σ s l))
    (hf : ∀ s, P.map (ρ s).toRingEquiv.toRingHom = P)
    (he : ¬ Algebra.IsAlgebraic L E) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (_ : Algebra L R)
      (_ : IsScalarTower k L R) (τ : G →* (R ≃ₐ[k] R)) (Q : R[X]),
      Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
      (∀ s l, τ s (algebraMap L R l) = algebraMap L R (σ s l)) ∧
      (∀ s, Q.map (τ s).toRingEquiv.toRingHom = Q) ∧
      adjoin L (Set.range Q.coeff) = ⊤ ∧
      values (algebraMap L R ∘ x) Q j ≠ values (algebraMap L R ∘ x) Q i ∧
      affRank k (values (algebraMap L R ∘ x) Q) i j <
        affRank k (values (algebraMap L E ∘ x) P) i j ∧
      Algebra.trdeg L E ≤ Algebra.trdeg L R + 1 := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hs' (s : G) (l : Fin n) : ∃ u, ρ s (algebraMap L E (x l)) = algebraMap L E (x u) := by
    obtain ⟨u,hu⟩ := hs s l
    exact ⟨u,by rw [hρ,hu]⟩
  obtain ⟨a,ha,b,hb,ha',hb',ht,hi'⟩ := h.invariant_chart hi hx hp hl hm hc hj hg he hs' hf
  obtain ⟨R,_,_,_,_,τ,Q,hq,hd,hq0,hτ,hQ,hj',hr,hdim⟩ :=
    cut_step hk (generated_fg hL hg) h.basis hm hc hj hg hρ hf ha hb ha' hb' ht hi'
  let D := adjoin L (Set.range Q.coeff)
  obtain ⟨u,U,hm',hd',hz,hu,hU,hg',hj'',hr'⟩ := shrink hq hq0 hj' hτ hQ
  exact ⟨D,inferInstance,_,_,inferInstance,u,U,hm',hd'.trans hd,hz,hu,hU,hg',hj'',
    hr'.trans_lt hr,hdim⟩

end Septic.Motions
