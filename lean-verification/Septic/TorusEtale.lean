import Septic.TorusFormalEtale
import Septic.TorusFiniteRing
import Septic.TorusEquation

/-! Записка 57. §2. Нормализация в поле одного корня Pₙ конечна и этальна над всем тором. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
open scoped IntermediateField

variable [CharZero k] [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

include hi hy

theorem etale :
    letI := (squares k hy).toAlgebra
    Algebra.Etale (torus k x) (torus k y) := by
  letI := (squares k hy).toAlgebra
  letI : IsScalarTower k (torus k x) (torus k y) :=
    IsScalarTower.of_algebraMap_eq fun c => ((squares k hy).commutes c).symm
  letI := noetherian_torus k x
  letI := square_finite hy k
  exact ⟨formal_etale hi (radical_independent hi hy) (squares_coord hy),
    Algebra.FinitePresentation.of_finiteType.mp (Module.Finite.finiteType _)⟩

theorem normalized_cover {z : Ω} (hz : (poly y).eval z = 0) :
    letI := (squares k hy).toAlgebra
    letI := (toField k y).toAlgebra
    letI := ((toField k y).comp (squares k hy)).toAlgebra
    ((generated k x)⟮z⟯).restrictScalars k = generated k y ∧
    IsFractionRing (torus k y) (generated k y) ∧
    IsIntegralClosure (torus k y) (torus k x) (generated k y) ∧
    Module.Finite (torus k x) (torus k y) ∧ Algebra.Etale (torus k x) (torus k y) := by
  obtain ⟨e,rfl⟩ := (poly_roots y _).mp hz
  exact ⟨by rw [primitive hi hy e,radical_eq hy k],torus_fraction k y,normalization hi hy,
    square_finite hy k,etale hi hy⟩

end Septic.Torus
