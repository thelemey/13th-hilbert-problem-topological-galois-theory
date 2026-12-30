import Septic.QuarticMotionLinearPiece
import Septic.QuarticMotionLinearDerivation
import Septic.QuarticMotionSquareCriterion

/-! Записка 62. §9. Обратная подстановка в первом порядке из касательного изоморфизма. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

theorem first_by_tangents (hc : ∀ a, constantCoeff (τ a) = e a)
    (ht : ∀ D : R →ₗ[k] k, AtPoint e D → ∃ v, tangentImage τ v = D)
    (q : Fin 3 → R) (hq : ∀ i, e (q i) = 0)
    (hd : ∀ v i, tangentImage τ v (q i) = v i) :
    FirstOrderChart e τ (MvPolynomial.aeval q) := by
  refine ⟨hc,fun a ha => ?_⟩
  have he : MvPolynomial.aeval q (piece 1 (τ a)) =
      ∑ i, coeff (Finsupp.single i 1) (τ a) • q i := by
    rw [piece_linear,map_sum]
    simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,Algebra.smul_def]
  rw [he]
  apply square_of_tangents
  · simp only [map_sub,map_sum,map_smul,hq,smul_zero,Finset.sum_const_zero,
      RingHom.mem_ker.mp ha,sub_zero]
  intro D hD
  obtain ⟨v,rfl⟩ := ht D hD
  rw [map_sub,map_sum,sub_eq_zero,tangentImage_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,hd,smul_eq_mul,mul_comm]

end Septic.QuarticMotion
