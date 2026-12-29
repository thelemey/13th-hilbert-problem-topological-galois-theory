import Septic.WildAction
import Septic.WildDescent
import Septic.WildSimple

/-! Записка 56. §3. Итерация препятствия для произвольного шага Артина–Шрейера с простыми полюсами. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open Polynomial IntermediateField
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
variable [IsScalarTower k K L] [IsAlgClosed k] [CharP K 17] (h : CurveField k K)

variable (σ : A7 →* (K ≃ₐ[k] K)) (hb : SimplePoles k b) [CharP L 17]
include h hz hg hb

theorem successor (τ : A7 →* (L ≃ₐ[k] L))
    (ht : ∀ g a, τ g (algebraMap K L a) = algebraMap K L (σ g a))
    (hf : ∀ g, τ g z = z) (hv : Vanishes σ) :
    CurveField k L ∧ finrank K L = 17 ∧ SimplePoles k z ∧ Vanishes τ := by
  obtain ⟨hs,ha⟩ := step_galois hz hg
  have H := upstairs (L:=L) h
  obtain ⟨v,hv',hp⟩ := hb.exists_pole
  have hr := step_degree_exact h hv' (Or.inl (hb.simple v hv' hp)) hz hg
  refine ⟨H,hr,hb.up hz hg h H,?_⟩
  exact wild_descent h H σ τ ht (r:=1) (by rw [pow_one];exact hr)
    (commute_deck hz hg σ τ ht hf) (hb.small hz hg h H) hv

theorem artin_schreier (hf : ∀ g, σ g b = b)
    (hv : invariantSpace h σ = ⊥) :
    ∃ (H : CurveField k L) (τ : A7 →* (L ≃ₐ[k] L)),
      (∀ g a, τ g (algebraMap K L a) = algebraMap K L (σ g a)) ∧ (∀ g, τ g z = z) ∧
      (∀ g u, Commute (τ g) (deck k K L u)) ∧ finrank K L = 17 ∧
      SimplePoles k z ∧ invariantSpace H τ = ⊥ := by
  have hm : minpoly K z = stepPoly b :=
    (minpoly.eq_of_irreducible_of_monic (hb.irreducible h)
      ((step_eval _ _).mpr hz) (step_monic _)).symm
  obtain ⟨τ,ht,hz'⟩ := lift_action hg σ hm hf
  obtain ⟨H,hr,hs,hu⟩ := successor hz hg h σ hb τ ht hz' ((invariant_vanishes h σ).mp hv)
  exact ⟨H,τ,ht,hz',commute_deck hz hg σ τ ht hz',hr,hs,(invariant_vanishes H τ).mpr hu⟩

end Septic.Wild
