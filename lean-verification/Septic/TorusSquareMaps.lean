import Septic.TorusEvaluation

/-! Записка 57. §2. Гомоморфизмы над базовым тором и наборы квадратных корней обратимых координат. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hj : AlgebraicIndependent k y)
    [Algebra (torus k x) (torus k y)] [IsScalarTower k (torus k x) (torus k y)]
    (hs : ∀ i, algebraMap (torus k x) (torus k y) (coord k x i) = coord k y i ^ 2)
    {R : Type} [CommRing R] [Algebra (torus k x) R]

theorem square_map_ext (f g : torus k y →ₐ[torus k x] R)
    (hj : AlgebraicIndependent k y)
    (he : ∀ i, f (coord k y i) = g (coord k y i)) : f = g := by
  letI : Algebra k R := ((algebraMap (torus k x) R).comp (algebraMap k (torus k x))).toAlgebra
  letI : IsScalarTower k (torus k x) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hh : f.restrictScalars k = g.restrictScalars k := ring_ext hj he
  exact AlgHom.ext fun a => DFunLike.congr_fun hh a

omit [IsScalarTower k (torus k x) (torus k y)] in
include hs in
theorem map_square (f : torus k y →ₐ[torus k x] R) (i : Fin n) :
    f (coord k y i) ^ 2 = algebraMap (torus k x) R (coord k x i) := by
  rw [← map_pow,← hs,f.commutes]

include hi hj hs in
theorem square_map (t : Fin n → R) (ht : ∀ i, IsUnit (t i))
    (he : ∀ i, t i ^ 2 = algebraMap (torus k x) R (coord k x i)) :
    ∃ f : torus k y →ₐ[torus k x] R, ∀ i, f (coord k y i) = t i := by
  let A := torus k x
  let B := torus k y
  letI : Algebra k R := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨g,hg,_⟩ := evaluate_units hj t ht
  have hh : g.comp (IsScalarTower.toAlgHom k A B) = IsScalarTower.toAlgHom k A R := by
    apply ring_ext hi
    intro i
    change g (algebraMap A B (coord k x i)) = algebraMap A R (coord k x i)
    rw [hs,map_pow,hg,he]
  let f : B →ₐ[A] R := { g.toRingHom with commutes' := fun a => DFunLike.congr_fun hh a }
  exact ⟨f,hg⟩

end Septic.Torus
