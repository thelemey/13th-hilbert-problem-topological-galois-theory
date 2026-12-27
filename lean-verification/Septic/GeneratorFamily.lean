import Septic.WedgeExpansion
import Mathlib.Algebra.Polynomial.Basis

/-! Записка 40, §2. Множители из степеней трансцендентного параметра
и действие на сопряжённых значениях. -/
namespace Septic
open Polynomial IntermediateField

variable {k E A M : Type} [Field k] [Field E] [Field A] [Field M]
    [Algebra k E] [Algebra E A] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    {n : ℕ}

theorem powers_independent {t : E} (ht : Transcendental k t) (n : ℕ) :
    LinearIndependent k (fun i : Fin n => t^i.val) := by
  have hh := (basisMonomials k).linearIndependent.map' (aeval t).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  have he := hh.comp (fun i : Fin n => i.val) Fin.val_injective
  simpa only [Function.comp_def,coe_basisMonomials,AlgHom.toLinearMap_apply,
    ← X_pow_eq_monomial,aeval_X_pow] using he

theorem scalar_outside {u : A} (hu : u ∉ (⊥ : IntermediateField E A))
    {s : E} (hs : s ≠ 0) : algebraMap E A s * u ∉ (⊥ : IntermediateField E A) := by
  intro h
  have hz := (⊥ : IntermediateField E A).mul_mem
    ((⊥ : IntermediateField E A).inv_mem (IntermediateField.algebraMap_mem _ s)) h
  exact hu (by simpa only [inv_mul_cancel_left₀ ((_root_.map_ne_zero (algebraMap E A)).mpr hs)] using hz)

theorem family_outside {t : E} (ht : Transcendental k t) {u : A}
    (hu : u ∉ (⊥ : IntermediateField E A)) {c : Fin n → k} (hc : c ≠ 0) :
    algebraMap E A (∑ j, c j • t^j.val) * u ∉ (⊥ : IntermediateField E A) := by
  apply scalar_outside hu
  intro h
  exact hc (funext (Fintype.linearIndependent_iff.mp (powers_independent ht n) c h))

theorem family_values (σ : A →ₐ[E] M) (u : A) (t : E) (c : Fin n → k) :
    σ (algebraMap E A (∑ j, c j • t^j.val) * u) =
      ∑ j, c j • (algebraMap E M (t^j.val) * σ u) := by
  rw [map_mul,σ.commutes,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply k E M,
    Algebra.smul_def,mul_assoc]

end Septic
