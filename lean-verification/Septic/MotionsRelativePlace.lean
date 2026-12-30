import Septic.MotionsStablePlace
import Septic.MotionsKeepRoots
import Septic.MotionsResidueAction

/-! Записка 61. §6. Специализация над заданным полем с действием на вычетах и сохранением относительных параметров. -/
namespace Septic.Motions
open IntermediateField Cardinal Places HasseWitt Torus
open scoped Classical IntermediateField
variable {k E G : Type} [Field k] [Field E] [Group G] [Algebra k E]
    {ρ : G →* (E ≃ₐ[k] E)} {T : Set E} {ι : Type} {v : ι → E} {f g : E}
variable {L : Type} [Field L] [Algebra k L] [Algebra L E] [IsScalarTower k L E]
    {J : Type} {x : J → L}

theorem join_base (hx : AlgebraicIndependent k x)
    (hv : AlgebraicIndependent L (Sum.elim ![f] v)) :
    AlgebraicIndependent k (Sum.elim ![f] (Sum.elim v (algebraMap L E ∘ x))) := by
  let e := (Equiv.sumAssoc (Fin 1) ι J).symm
  have he : Sum.elim ![f] (Sum.elim v (algebraMap L E ∘ x)) =
      Sum.elim (Sum.elim ![f] v) (algebraMap L E ∘ x) ∘ e := by
    funext l
    rcases l with i|i|i <;> rfl
  rw [he]
  exact (hx.sumElim_comp hv).comp e e.injective

set_option maxHeartbeats 1500000 in
theorem relative_place [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite G] [Finite ι] [Finite J]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (he : (⊤ : IntermediateField k E).FG) (ht : T.Finite)
    (hx : IsTranscendenceBasis k x)
    (hi : AlgebraicIndependent k ![f,g]) (hv : AlgebraicIndependent L (Sum.elim ![f] v))
    (hf : ∀ σ, ρ σ f = f) (hg : ∀ σ, ρ σ g = g) :
    ∃ (V : ValuationSubring E) (_ : Algebra k (Resid V)) (_ : Algebra L (Resid V))
      (_ : IsScalarTower k L (Resid V)) (τ : G →* (Resid V ≃ₐ[k] Resid V))
      (w : ι → Resid V) (a b : k),
      (∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c)) ∧
      (∀ c, Reduces V (algebraMap L E c) (algebraMap L (Resid V) c)) ∧
      (∀ z ∈ T, ∃ r, Reduces V z r ∧ (z ≠ 0 → r ≠ 0)) ∧
      (∀ σ {z r}, Reduces V z r → Reduces V (ρ σ z) (τ σ r)) ∧
      (∀ i, Reduces V (v i) (w i)) ∧ AlgebraicIndependent L w ∧
      algebraMap k E b - (f + algebraMap k E a * g) ≠ 0 ∧
      Reduces V (algebraMap k E b - (f + algebraMap k E a * g)) 0 := by
  obtain ⟨V,_,u,a,b,hc,hr,hσ,hu,hu',hn,h0⟩ :=
    stable_place hk he ht hi (join_base hx.1 hv) hf hg
  obtain ⟨τ,hτ⟩ := residue_action hc hσ
  have hy : AlgebraicIndependent k (u ∘ Sum.inr) := hu'.comp _ Sum.inr_injective
  obtain ⟨j,hj⟩ := keep_roots hx hc (fun l => hu (Sum.inr l)) hy
  letI : Algebra L (Resid V) := j.toRingHom.toAlgebra
  letI : IsScalarTower k L (Resid V) := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let w := u ∘ Sum.inl
  refine ⟨V,_,_,inferInstance,τ,w,a,b,hc,hj,hr,hτ,fun i => hu (Sum.inl i),?_,hn,h0⟩
  apply independent_over_basis hx
  have hh : Sum.elim (algebraMap L (Resid V) ∘ x) w = u ∘ Equiv.sumComm J ι := by
    funext l
    cases l with
    | inl i => exact (hj (x i)).unique (hu (Sum.inr i))
    | inr i => rfl
  rw [hh]
  exact hu'.comp _ (Equiv.sumComm _ _).injective

end Septic.Motions
