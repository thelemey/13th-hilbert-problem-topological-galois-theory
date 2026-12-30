import Septic.TorusNormalRing

/-! Записка 57. §2. Конечность морфизма возведения координат в квадрат и его нормализация. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
noncomputable section
open scoped nonZeroDivisors

variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

theorem finite_generators {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (S : Set B) (hf : S.Finite) (he : Algebra.adjoin k S = ⊤)
    (hi : ∀ b ∈ S, IsIntegral A b) : Module.Finite A B := by
  have ha : Algebra.adjoin A S = ⊤ := by
    have hh : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le (fun b h => show b ∈ Algebra.adjoin A S from Algebra.subset_adjoin h)
    rw [he] at hh
    exact eq_top_iff.mpr (fun b _ => hh (show b ∈ (⊤ : Subalgebra k B) from trivial))
  have hg := fg_adjoin_of_finite hf hi
  rw [ha] at hg
  exact ⟨hg⟩

include hy

theorem square_le (k : Type) [Field k] [Algebra k Ω] : torus k x ≤ torus k y := by
  apply Algebra.adjoin_le
  rintro a (⟨i,rfl⟩|⟨i,rfl⟩)
  · rw [← hy]
    exact pow_mem (coord k y i).property _
  change (x i)⁻¹ ∈ torus k y
  rw [← hy,← inv_pow]
  exact pow_mem (recip k y i).property _

def squares (k : Type) [Field k] [Algebra k Ω] (hy : ∀ i, y i ^ 2 = x i) :
    torus k x →ₐ[k] torus k y := Subalgebra.inclusion (square_le hy k)

theorem squares_coord (i : Fin n) : squares k hy (coord k x i) = coord k y i ^ 2 :=
  Subtype.ext (hy i).symm

theorem squares_recip (i : Fin n) : squares k hy (recip k x i) = recip k y i ^ 2 :=
  Subtype.ext (show (x i)⁻¹ = (y i)⁻¹ ^ 2 by rw [← hy,inv_pow])

theorem square_finite (k : Type) [Field k] [Algebra k Ω] :
    letI := (squares k hy).toAlgebra
    Module.Finite (torus k x) (torus k y) := by
  letI := (squares k hy).toAlgebra
  let A := torus k x
  let B := torus k y
  letI : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq fun c => ((squares k hy).commutes c).symm
  let S := Set.range (coord k y) ∪ Set.range (recip k y)
  have hh : ∀ b ∈ S, IsIntegral A b := by
    rintro b (⟨i,rfl⟩|⟨i,rfl⟩)
    · apply IsIntegral.of_pow (n:=2) (by decide)
      rw [← squares_coord hy i]
      exact isIntegral_algebraMap
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [← squares_recip hy i]
    exact isIntegral_algebraMap
  exact finite_generators S ((Set.finite_range _).union (Set.finite_range _)) (torus_gen k y) hh

include hi in
theorem normalization [CharZero Ω] :
    letI := (squares k hy).toAlgebra
    letI := (toField k y).toAlgebra
    letI := ((toField k y).comp (squares k hy)).toAlgebra
    IsIntegralClosure (torus k y) (torus k x) (generated k y) := by
  letI := (squares k hy).toAlgebra
  letI := (toField k y).toAlgebra
  letI := ((toField k y).comp (squares k hy)).toAlgebra
  letI : IsScalarTower (torus k x) (torus k y) (generated k y) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := square_finite hy k
  letI := normal_torus (radical_independent hi hy)
  letI := torus_fraction k y
  exact IsIntegralClosure.of_isIntegrallyClosed _ _ _

end

end Septic.Torus
