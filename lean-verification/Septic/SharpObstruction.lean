import Septic.SharpSingular
import Septic.SharpScale
import Septic.PencilExtension

/-! Записка 41, §12. Если коэффициенты можно специализировать
в 0,0,X, то всякая особая связь требует расширения поля
коэффициентов степени, кратной трём. -/
namespace Septic.Sharp
open Polynomial Module

variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {k : Type} [Field k] [CharZero k]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    {F : Type} [Field F] [Algebra K F]

theorem obstruction (φ : R →+* k[X]) {a b c : R} (ha : φ a = 0)
    (hb : φ b = 0) (hc : φ c = X) {W : Mat3 F} (hn : W ≠ 0) (hz : W.det = 0)
    (h : let ψ := (algebraMap K F).comp (algebraMap R K)
         rows (ψ a) (ψ b) (ψ c) W = 0) : 3 ∣ finrank K F := by
  let ψ := (algebraMap K F).comp (algebraMap R K)
  have hi : Function.Injective ψ := (algebraMap K F).injective.comp (IsFractionRing.injective R K)
  have hbc : ψ b+ψ c ≠ 0 := by
    intro he
    rw [← map_add,← map_zero ψ] at he
    have hh := congrArg φ (hi he)
    rw [map_add,hb,hc,zero_add,map_zero] at hh
    exact X_ne_zero hh
  let U := pencil a b c 1 0
  let V := pencil a b c 0 1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := specialize_pencil (c := c) φ ha hb
  rw [hc] at h₁ h₂ h₃ h₄
  have hw : (2 : k[X])*X^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ X_ne_zero)
  have hl : lead (X : k[X]) ≠ 0 := by
    have hd : (lead (X : k[X])).natDegree = 3 := by unfold lead; compute_degree!
    intro he
    simp [he] at hd
  have hv : ψ (detA U V) ≠ 0 := by
    intro he
    have hh := hi (he.trans (map_zero ψ).symm)
    exact mul_ne_zero hw hl (h₁.symm.trans ((congrArg φ hh).trans (map_zero φ)))
  obtain ⟨z,hr⟩ := singular_root_map ψ hbc h hn hz hv
  exact three_dvd (scaled_specialization (K := K) φ hw h₁ h₂ h₃ h₄) z hr

end Septic.Sharp
