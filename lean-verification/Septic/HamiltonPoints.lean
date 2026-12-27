import Septic.NewtonThree
import Septic.SepticTheta
import Septic.CrossRank

/-! Записка 44, §§1–2. Гамильтоновы уравнения в фиксированной
аффинной координате равносильны отсутствию трёх старших коэффициентов
после ведущего. Для этой эквивалентности различность точек не нужна. -/
namespace Septic
open Polynomial Finset

variable {M : Type} [Field M] {x : Label → M} {a b c : M}

def Hamilton (x : Label → M) : Prop :=
  ∑ i, x i = 0 ∧ ∑ i, x i^2 = 0 ∧ ∑ i, x i^3 = 0

noncomputable abbrev sevenPolynomial (x : Label → M) := pointsPolynomial univ x

theorem seven_degree (x : Label → M) : (sevenPolynomial x).natDegree = 7 := by
  simp [sevenPolynomial,pointsPolynomial,Label]

theorem seven_leading (x : Label → M) : (sevenPolynomial x).coeff 7 = 1 := by
  rw [← seven_degree x,coeff_natDegree]
  exact (monic_prod_X_sub_C x univ).leadingCoeff

theorem seven_coefficients [CharZero M] (x : Label → M) :
    Hamilton x ↔ (sevenPolynomial x).coeff 6 = 0 ∧ (sevenPolynomial x).coeff 5 = 0 ∧
      (sevenPolynomial x).coeff 4 = 0 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := newton_three univ x
  rw [coeff_reverse,seven_degree,revAt_le (by decide : 1 ≤ 7)] at h₁
  rw [coeff_reverse,seven_degree,revAt_le (by decide : 2 ≤ 7)] at h₂
  rw [coeff_reverse,seven_degree,revAt_le (by decide : 3 ≤ 7)] at h₃
  norm_num at h₁ h₂ h₃
  constructor
  · rintro ⟨u,v,w⟩
    rw [u] at h₁
    rw [u,v] at h₂
    rw [u,v,w] at h₃
    exact ⟨by simpa using h₁,by simpa using h₂,by simpa using h₃⟩
  · rintro ⟨u,v,w⟩
    rw [u] at h₁
    have hu : ∑ i, x i = 0 := by simpa using h₁.symm
    rw [v,hu] at h₂
    rw [w,hu] at h₃
    exact ⟨hu,by simpa using h₂.symm,by simpa using h₃.symm⟩

theorem septic_product (hx : RootLabels a b c x) : sevenPolynomial x = septic a b c := by
  apply sub_eq_zero.mp
  apply vanishes_at_seven hx.inj
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases h : n = 7
    · subst n
      simp [seven_leading,septic,coeff_X_pow,coeff_C_mul,coeff_one]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [seven_degree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [degree_septic]; omega),sub_zero]
  · intro i
    rw [map_sub,eval_septic,hx.roots,sub_zero,sevenPolynomial,pointsPolynomial,map_prod]
    exact prod_eq_zero (mem_univ i) (by rw [map_sub,aeval_X,aeval_C]; simp)

theorem septic_hamilton [CharZero M] (hx : RootLabels a b c x) : Hamilton x := by
  rw [seven_coefficients,septic_product hx]
  simp [septic,coeff_X_pow,coeff_C_mul,coeff_one]

theorem septic_crossRank {k : Type} [Field k] [CharZero k] [CharZero M] [IsAlgClosed M]
    [Algebra k M] (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) : crossRank k x = 3 := by
  have r : Realizes k x := by
    intro g
    obtain ⟨σ,_,hs⟩ := even_motion h hx ht g.property
    exact ⟨σ,hs⟩
  exact (crossRank_three r hx.inj ht).mpr (septic_theta_ne h hx ht)

end Septic
