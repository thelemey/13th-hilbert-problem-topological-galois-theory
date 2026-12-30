import Septic.MotionsExactCycle

/-! Записка 61. §6. Итерация с сохранением группы до конечного расширения, реализующего точный ранг. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

set_option maxHeartbeats 1500000 in
theorem Family.iteration [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite G]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (hL : (⊤ : IntermediateField k L).FG)
    (h : Family k n m f) (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hs : ∀ g l, ∃ u, σ g (x l) = x u)
    (hp : 0 < P.natDegree) (hl : P.natDegree+1 < n)
    (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤)
    (hρ : ∀ s l, ρ s (algebraMap L E l) = algebraMap L E (σ s l))
    (hf : ∀ s, P.map (ρ s).toRingEquiv.toRingHom = P)
    (hsharp : (affRank k (values (algebraMap L E ∘ x) P) i j : Cardinal) =
      Algebra.trdeg L E + (min m (n-1-P.natDegree) : ℕ))
    {s : ℕ} (ht : Algebra.trdeg L E = s) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (_ : Algebra L R)
      (_ : IsScalarTower k L R) (τ : G →* (R ≃ₐ[k] R)) (Q : R[X]),
      FiniteDimensional L R ∧ Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
      (∀ s l, τ s (algebraMap L R l) = algebraMap L R (σ s l)) ∧
      (∀ s, Q.map (τ s).toRingEquiv.toRingHom = Q) ∧
      adjoin L (Set.range Q.coeff) = ⊤ ∧
      values (algebraMap L R ∘ x) Q j ≠ values (algebraMap L R ∘ x) Q i ∧
      affRank k (values (algebraMap L R ∘ x) Q) i j = min m (n-1-P.natDegree) := by
  induction s generalizing E with
  | zero =>
    rw [Nat.cast_zero] at ht
    letI := trdeg_eq_zero_iff.mp ht
    have hh : (⊤ : IntermediateField L E).FG := hg ▸ fg_adjoin_of_finite (finite_coefficients P)
    rw [ht,zero_add,Nat.cast_inj] at hsharp
    exact ⟨E,inferInstance,_,_,inferInstance,ρ,P,finite_of_fg_of_isAlgebraic hh,hm,rfl,hc,hρ,
      hf,hg,hj,hsharp⟩
  | succ s ih =>
    have he : ¬ Algebra.IsAlgebraic L E := by
      intro h'
      have h0 := trdeg_eq_zero_iff.mpr h'
      rw [ht] at h0
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s) h0
    obtain ⟨R,_,_,_,_,τ,Q,hq,hd,hq0,hτ,hQ,hg',hj',_,ht',hs'⟩ :=
      h.exact_cycle hk hL hi hx hs hp hl hm hc hj hg hρ hf hsharp he
    have hr : Algebra.trdeg L R = s := by
      rw [ht,Nat.cast_succ] at ht'
      exact le_antisymm ((add_le_add_iff_of_lt_aleph0 one_lt_aleph0).mp ht'.ge)
        ((add_le_add_iff_of_lt_aleph0 one_lt_aleph0).mp ht'.le)
    rw [← hd]
    exact ih (by omega) (by omega) hq hq0 hj' hg' hτ hQ hs' hr

end Septic.Motions
