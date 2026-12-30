import Septic.QuarticMotionSeriesPoint

/-! Записка 62. §9. Обратный переход от линейной части к любой однородной части. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

theorem FirstOrderChart.layer (h : FirstOrderChart e τ l) (ha : a ∈ RingHom.ker e ^ n) :
    n ≤ (τ a).order ∧ a - l (piece n (τ a)) ∈ RingHom.ker e ^ (n + 1) := by
  induction n generalizing a with
  | zero =>
    refine ⟨by simp,?_⟩
    rw [piece_zero_degree,h.center,← MvPolynomial.algebraMap_eq,l.commutes,
      zero_add,pow_one,RingHom.mem_ker,map_sub,e.commutes,Algebra.algebraMap_self,
      RingHom.id_apply,sub_self]
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨ho,hu⟩ := ih hx
      have hv : (1 : ℕ∞) ≤ (τ y).order :=
        positive_order_of_zero ((h.center _).trans (RingHom.mem_ker.mp hy))
      have ht : l (piece n (τ x)) ∈ RingHom.ker e ^ n := by
        have hh := Ideal.pow_le_pow_right (I:=RingHom.ker e) (Nat.le_succ n) hu
        simpa only [sub_sub_cancel] using sub_mem hx hh
      rw [map_mul,Nat.cast_succ,series_piece_mul (q:=1) ho (by simpa using hv),map_mul]
      refine ⟨(add_le_add ho hv).trans le_order_mul,?_⟩
      have h₁ := Ideal.mul_mem_mul hu hy
      have h₂ := Ideal.mul_mem_mul ht (h.inverse _ hy)
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      rw [← sub_add_sub_cancel (x*y) (l (piece n (τ x))*y)
        (l (piece n (τ x))*l (piece 1 (τ y))),← sub_mul,← mul_sub]
      exact add_mem h₁ h₂
    rw [map_add,piece_add,map_add,add_sub_add_comm]
    exact ⟨(le_min hx.1 hy.1).trans min_order_le_add,add_mem hx.2 hy.2⟩

end Septic.QuarticMotion
