import Septic.QuarticMotionBig
import Mathlib.Tactic.FieldSimp
import Septic.DifferentialCriterion

/-! Записка 62. §6. Якобиан двух отношений и определитель трёх координат. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}
variable {k : Type} [Field k] [Algebra k M] {D E : Derivation k M M}

theorem ratio_volume (D E : Derivation k M M) {x : M} (hx : x ≠ 0) (y z : M) :
    x^3 * (D (y/x) * E (z/x) - E (y/x) * D (z/x)) =
      vol ![x,y,z] ![D x,D y,D z] ![E x,E y,E z] := by
  change _ = x*D y*E z - x*D z*E y - y*D x*E z + y*D z*E x + z*D x*E y - z*D y*E x
  simp only [Derivation.leibniz_div,smul_eq_mul]
  field_simp
  ring

variable [CharZero M]

theorem Big.independent (h : Big k u) :
    ∃ i j l, u i ≠ 0 ∧ AlgebraicIndependent k ![u j / u i,u l / u i] := by
  obtain ⟨D,E,hh⟩ := h
  obtain ⟨i,j,l,hi,hn⟩ := hh.minor
  refine ⟨i,j,l,hi,?_⟩
  by_contra hd
  have he := wedge_det ![D,E] ![u j / u i,u l / u i]
  rw [wedge_zero_of_dependent hd,map_zero,Matrix.det_fin_two] at he
  change 0 = D (u j/u i) * E (u l/u i) - E (u j/u i) * D (u l/u i) at he
  apply hn
  exact (ratio_volume D E hi (u j) (u l)).symm.trans (by rw [← he,mul_zero])

theorem big_of_ratios {i j l : I} (hi : u i ≠ 0)
    (h : AlgebraicIndependent k ![u j / u i,u l / u i]) : Big k u := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h
  refine ⟨d 0,d 1,?_⟩
  let f : (I → M) →ₗ[M] (Fin 3 → M) :=
    LinearMap.pi fun n => LinearMap.proj (![i,j,l] n)
  apply Free.before f
  apply free_of_vol
  have h₀ : d 0 (u j/u i) = 1 := hd 0 0
  have h₁ : d 1 (u j/u i) = 0 := hd 0 1
  have h₂ : d 0 (u l/u i) = 0 := hd 1 0
  have h₃ : d 1 (u l/u i) = 1 := hd 1 1
  have he := ratio_volume (d 0) (d 1) hi (u j) (u l)
  rw [h₀,h₁,h₂,h₃,mul_one,zero_mul,sub_zero,mul_one] at he
  exact ne_of_eq_of_ne he.symm (pow_ne_zero 3 hi)

end Septic.QuarticMotion
