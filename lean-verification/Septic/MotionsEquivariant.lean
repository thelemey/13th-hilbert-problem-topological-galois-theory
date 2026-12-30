import Septic.MotionsDominance
import Septic.MotionsIteration
import Septic.MotionsRationalVariables
import Septic.MotionsFreePolynomial

/-! Записка 61. §6. Достижение нижней границы с продолжением действия произвольной конечной группы. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

set_option maxHeartbeats 1500000 in
theorem Family.equivariant [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite G]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (hL : (⊤ : IntermediateField k L).FG)
    (h : Family k n m f) (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hs : ∀ g l, ∃ u, σ g (x l) = x u)
    {d : ℕ} (hd : 0 < d) (hl : d+1 < n) (hr : n-1-d ≤ m) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (_ : Algebra L R)
      (_ : IsScalarTower k L R) (τ : G →* (R ≃ₐ[k] R)) (Q : R[X]),
      FiniteDimensional L R ∧ Q.Monic ∧ Q.natDegree = d ∧ Q.coeff 0 = 0 ∧
      (∀ s l, τ s (algebraMap L R l) = algebraMap L R (σ s l)) ∧
      (∀ s, Q.map (τ s).toRingEquiv.toRingHom = Q) ∧
      adjoin L (Set.range Q.coeff) = ⊤ ∧
      (∃ i j, values (algebraMap L R ∘ x) Q j ≠ values (algebraMap L R ∘ x) Q i) ∧
      ∀ i j, values (algebraMap L R ∘ x) Q j ≠ values (algebraMap L R ∘ x) Q i →
        affRank k (values (algebraMap L R ∘ x) Q) i j = n-1-d := by
  obtain ⟨B,_,_,_,_,u,v,hu,hv,_,hg,ht⟩ := rational_variables σ (d-1)
  letI : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  obtain ⟨U,hm,hu',hc,_,hg',hU⟩ := free_polynomial v hv hg
  have he : U.natDegree = d := by omega
  have hp : 0 < U.natDegree := by omega
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := two_values ((algebraMap L B).injective.comp hi) hp (by omega) i
  have hsharp := (h.dominance hi hx hp (by omega) (by omega) hm hc hj hg'
    (by rw [he];exact ht)).2
  obtain ⟨R,_,_,_,_,τ,Q,hfin,hq,hq',hq0,hτ,hQ,hgen,hj',hrk⟩ :=
    h.iteration hk hL hi hx hs hp (by omega) hm hc hj hg' hu hU hsharp ht
  rw [he,min_eq_right hr] at hrk
  refine ⟨R,inferInstance,_,_,inferInstance,τ,Q,hfin,hq,hq'.trans he,hq0,hτ,hQ,hgen,⟨i,j,hj'⟩,
    fun a b hb => ?_⟩
  exact (other_chart k hb hj').trans hrk

end Septic.Motions
