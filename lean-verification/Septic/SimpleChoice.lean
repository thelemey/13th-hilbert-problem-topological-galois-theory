import Septic.HessianOpen
import Septic.PencilChoice

/-! Записки 47 и 49. При общем выборе коэффициентов можно одновременно
потребовать простоту гессиана над алгебраическим замыканием и все условия
леммы 5 на пучок. Для простоты достаточно сюръективности на значениях. -/
namespace Septic
open IntermediateField Diagram
variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra E M]
    {D : IntermediateField k M} {π : A7 ≃* (M ≃ₐ[E] M)} {w : Label → M} {u : M}
    {d : Derivation k M M}

noncomputable def sevenValues (w : Label → M) : (Fin 14 → M) →ₗ[M] (Label → M) where
  toFun c i := sevenJets w (fun _ => 1) c (.inl i)
  map_add' c b := by funext i; simp
  map_smul' a c := by funext i; simp

theorem sevenValues_onto (hw : Function.Injective w) : Function.Surjective (sevenValues w) := by
  intro t
  obtain ⟨c,hc⟩ := (sevenJets_bijective (v := fun _ => 1) hw fun _ => one_ne_zero).2
    (Sum.elim t 0)
  exact ⟨c,funext fun i => congrFun hc (.inl i)⟩

theorem sevenValues_eval (w : Label → M) (c : Fin 14 → k) :
    sevenValues w (algebraMap k M ∘ c) = polynomialLabels (choicePolynomial c) w := by
  funext i
  change Polynomial.eval (w i) _ = _
  rw [extend_coefficients,Polynomial.eval_map]
  rfl

theorem hessian_polynomial (k N : Type) [Field k] [Infinite k] [Algebra k M]
    [Field N] [CharZero N] [Algebra M N] [Algebra.IsAlgebraic M N]
    (hw : Function.Injective w) :
    ∃ p : MvPolynomial (Fin 14) M, p ≠ 0 ∧
      ∀ c : Fin 14 → k, MvPolynomial.eval (algebraMap k M ∘ c) p ≠ 0 →
        SimpleHessian (algebraMap M N ∘ polynomialLabels (choicePolynomial c) w) := by
  obtain ⟨p,hp,hh⟩ := hessian_open M N
  obtain ⟨q,hq⟩ := linear_substitution (sevenValues w) p
  obtain ⟨v,hv⟩ := open_linear k (sevenValues_onto hw) hp
  refine ⟨q,fun h => hv (by rw [← hq,h,map_zero]),fun c hc => hh _ ?_⟩
  rwa [hq,sevenValues_eval] at hc

variable [IsAlgClosed k] [CharZero k] [CharZero M]
    [Algebra k E] [IsScalarTower k E M] {a b c : M} {x : Label → M}

theorem general_simple (N : Type) [Field N] [Algebra M N] [Algebra k N]
    [IsScalarTower k M N] [IsAlgClosed N] [Algebra.IsAlgebraic M N] [CharZero N]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k M = 3) (hd : Algebra.trdeg k D = 1)
    (hu : u ∈ D) (hn : Transcendental k u) (hδ : d u = 1)
    (π : A7 ≃* (M ≃ₐ[E] M)) (hw : PermutesSeven π w)
    (hin : Function.Injective w) (hm : ∀ i, w i ∈ D) :
    ∃ q : MvPolynomial (Fin 14) M, q ≠ 0 ∧
      ∀ c : Fin 14 → k, MvPolynomial.eval (algebraMap k M ∘ c) q ≠ 0 →
        let t := polynomialLabels (choicePolynomial c) w
        GoodChoice N π D x t ∧ SimpleHessian (algebraMap M N ∘ t) := by
  obtain ⟨q,hq,h⟩ := general_polynomial N hi hx he hd hu hn hδ π hw hin hm
  obtain ⟨p,hp,hh⟩ := hessian_polynomial k N hin
  refine ⟨q*p,mul_ne_zero hq hp,fun v hv => ?_⟩
  rw [map_mul] at hv
  exact ⟨h v (left_ne_zero_of_mul hv),hh v (right_ne_zero_of_mul hv)⟩

theorem CurveFreedom.simple_choice (N : Type) [Field N] [Algebra M N] [Algebra k N]
    [IsScalarTower k M N] [IsAlgClosed N] [Algebra.IsAlgebraic M N] [CharZero N]
    (h : CurveFreedom k π D) (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (he : Algebra.trdeg k M = 3) (hd : Algebra.trdeg k D = 1) :
    ∃ t, GoodChoice N π D x t ∧ SimpleHessian (algebraMap M N ∘ t) := by
  obtain ⟨_,_,_,hw,hin,hm,hu,hn,_,hδ,_⟩ := h
  obtain ⟨q,hq,hh⟩ := general_simple N hi hx he hd hu hn hδ π hw hin hm
  obtain ⟨y,hy⟩ := dense_coefficients k hq
  exact ⟨_,hh y hy⟩

end Septic
