import Septic.ThetaKernel
import Septic.SquareOrbit

/-! Записка 41, §10. Второе ядро и точное сведение сравнения
двух форм к пересечениям с образом одного и того же J. -/
namespace Septic
open Module Submodule

variable {k E A M : Type} [Field k] [Field E] [Field A] [Field M]
    [Algebra k E] [Algebra k A] [Algebra E A] [IsScalarTower k E A]
    [CharZero E] [FiniteDimensional E A]

noncomputable abbrev oddPlane (E : Type) [Field E] [Algebra E A] (x : A) :=
  span E ({x⁻¹,x,x^3} : Set A)

omit [FiniteDimensional E A] [CharZero E] in
theorem mul_mem_plane (E : Type) [Field E] [Algebra E A] {x : A} (hx : x ≠ 0) (z : A) :
    x*z ∈ quadPlane E (x^2) ↔ z ∈ oddPlane E x := by
  rw [quadPlane,oddPlane,mem_three_span,mem_three_span]
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  apply exists_congr
  intro w
  conv_rhs => rw [← mul_right_inj' hx]
  have he (a b c : A) : x*(a*x⁻¹+b*x+c*x^3) = a*1+b*x^2+c*(x^2)^2 := by
    field_simp
  rw [he]

theorem square_plane {x : A} (hx : x ≠ 0) (δ : Derivation k E E) :
    derivativeEval k E (x^2) δ ∈ quadPlane E (x^2) ↔
      derivativeEval k E x δ ∈ oddPlane E x := by
  conv_rhs => rw [← mul_mem_plane E hx,← (quadPlane E (x^2)).smul_mem_iff (by norm_num : (2 : E) ≠ 0)]
  have he : prolong A δ (x^2) = (2 : E) • (x * prolong A δ x) := by
    rw [pow_two,Derivation.leibniz,smul_eq_mul,Algebra.smul_def,map_ofNat,two_mul]
  exact iff_of_eq (congrArg (· ∈ quadPlane E (x^2)) he)

variable [Algebra k M] [Algebra E M] [Algebra A M]
    [IsScalarTower k E M] [IsScalarTower k A M] [IsScalarTower E A M]
    [CharZero A] [CharZero M] [IsGalois E M] [FiniteDimensional E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) {y : Label → M} (hy : PermutesSeven ρ y)
    (hi : Function.Injective y) (ht : Algebra.trdeg k E = 3)
    (i : Label) {x : A} (hx : algebraMap A M x = y i)

include hy hi ht hx

theorem theta_square_kernel :
    theta k (fun j => y j ^ 2) = 0 ↔
      LinearMap.ker ((oddPlane E x).mkQ.comp (derivativeEval k E x)) ≠ ⊥ := by
  have hn : x ≠ 0 := by
    intro he
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨g,hg⟩ := moveLabel i j
    have hh := hy g i
    rw [hg,← hx,he,map_zero,map_zero] at hh
    exact hj (hi (hh.symm.trans ((map_zero _).symm.trans (he ▸ hx))))
  have hr : Realizes E y := fun g => ⟨ρ g,hy g⟩
  have hh : algebraMap A M (x^2) = y i ^ 2 := by rw [map_pow,hx]
  rw [theta_kernel ρ (PermutesSeven.square ρ hy) (square_injective hr hi) ht i hh,
    quotient_ker_iff,quotient_ker_iff]
  exact exists_congr fun δ => and_congr_right fun _ => square_plane hn δ

theorem theta_intersections (hj : Function.Injective (derivativeEval k E x)) :
    let T := LinearMap.range (derivativeEval k E x)
    (theta k y = 0 ↔ T ⊓ quadPlane E x ≠ ⊥) ∧
    (theta k (fun j => y j ^ 2) = 0 ↔ T ⊓ oddPlane E x ≠ ⊥) :=
  ⟨(theta_kernel ρ hy hi ht i hx).trans (quotient_ker_intersection _ _ hj),
    (theta_square_kernel ρ hy hi ht i hx).trans (quotient_ker_intersection _ _ hj)⟩

theorem both_theta_zero (hj : ¬ Function.Injective (derivativeEval k E x)) :
    theta k y = 0 ∧ theta k (fun j => y j ^ 2) = 0 :=
  ⟨(theta_kernel ρ hy hi ht i hx).mpr (quotient_ker_of_noninjective _ _ hj),
    (theta_square_kernel ρ hy hi ht i hx).mpr (quotient_ker_of_noninjective _ _ hj)⟩

end Septic
