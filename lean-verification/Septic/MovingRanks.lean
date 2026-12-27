import Septic.MovingRigid
import Septic.RankOne
import Septic.ExternalArguments

/-! Записка 43, лемма 2. У любой подходящей пары внешних
параметров дробь имеет ранг один, квадрат имеет ранг три. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k M] [Algebra E M]
    {p q : M} {D : IntermediateField k M} {t : Label → M}

theorem moving_injective (hi : Function.Injective t) (hn : p-q ≠ 0)
    (ht : ∀ i, t i-q ≠ 0) : Function.Injective (moving p q ∘ t) := by
  intro i j h
  have he := (div_eq_div_iff (ht i) (ht j)).mp h
  apply hi
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left hn
  linear_combination he

theorem moving_rank (k : Type) [Field k] [Algebra k M] (hn : p-q ≠ 0)
    (ht : ∀ i, t i-q ≠ 0) : crossRank k (moving p q ∘ t) = crossRank k t := by
  have h : (1:M)*(-q)-(-p)*1 ≠ 0 := by
    convert hn using 1
    ring
  have he : moving p q = fractional 1 (-p) 1 (-q) := by
    ext x; simp [moving,fractional,sub_eq_add_neg]
  rw [he]
  exact rank_fractional h (by simpa [sub_eq_add_neg] using ht)

theorem PermutesSeven.moving_pair (π : A7 ≃* (M ≃ₐ[E] M))
    (h : PermutesSeven π t) (p q : E) :
    PermutesSeven π (moving (algebraMap E M p) (algebraMap E M q) ∘ t) := by
  intro g i
  simp only [Function.comp_apply,moving,map_div₀,map_sub,AlgEquiv.commutes,h g i]

theorem moving_ranks [CharZero k] [CharZero M] [IsAlgClosed k]
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q)
    (rv : Realizes k (moving p q ∘ t)) :
    Function.Injective (moving p q ∘ t) ∧ crossRank k (moving p q ∘ t) = 1 ∧
      crossRank k (fun i => moving p q (t i)^2) = 3 := by
  have hn := moving_distinct hq
  have ht' (i : Label) := second_pole hq (ht i)
  have hj := moving_injective hi hn ht'
  refine ⟨hj,(moving_rank k hn ht').trans (crossRank_curve r hi D hd ht),?_⟩
  have hs : Realizes k (fun i => moving p q (t i)^2) := by
    intro g
    obtain ⟨σ,hσ⟩ := rv g
    exact ⟨σ,fun i => (map_pow σ _ _).trans (congrArg (· ^ 2) (hσ i))⟩
  apply (crossRank_three hs (square_injective rv hj) hm).mpr
  intro h
  obtain ⟨d,hz,hv⟩ := (theta_velocity hm hs (square_injective rv hj)).mp h
  exact hz (moving_rigid hd hm ht hi r hp hq d hv)

end Septic
