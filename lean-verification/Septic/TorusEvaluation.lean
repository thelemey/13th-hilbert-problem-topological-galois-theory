import Septic.TorusDenominators

/-! Записка 57. §2. Отображения координатного кольца тора определяются произвольным набором обратимых координат. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
noncomputable section
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [Algebra k R]

theorem ring_ext (hi : AlgebraicIndependent k x) {f g : torus k x →ₐ[k] R}
    (he : ∀ i, f (coord k x i) = g (coord k x i)) : f = g := by
  letI := (polyToRing k x).toAlgebra
  letI : IsScalarTower k (MvPolynomial (Fin n) k) (torus k x) :=
    IsScalarTower.of_algebraMap_eq fun a => ((polyToRing k x).commutes a).symm
  letI : IsLocalization (denominators k n) (torus k x) := torus_localization hi
  apply IsLocalization.algHom_ext (denominators k n)
  apply MvPolynomial.algHom_ext
  intro i
  change f (polyToRing k x (X i)) = g (polyToRing k x (X i))
  rw [polyToRing,aeval_X,he]

theorem evaluate_units (hi : AlgebraicIndependent k x) (t : Fin n → R) (ht : ∀ i, IsUnit (t i)) :
    ∃! f : torus k x →ₐ[k] R, ∀ i, f (coord k x i) = t i := by
  letI := (polyToRing k x).toAlgebra
  letI : IsScalarTower k (MvPolynomial (Fin n) k) (torus k x) :=
    IsScalarTower.of_algebraMap_eq fun a => ((polyToRing k x).commutes a).symm
  letI : IsLocalization (denominators k n) (torus k x) := torus_localization hi
  have hh (i : Fin n) : IsUnit (aeval t (X i : MvPolynomial (Fin n) k)) := by
    rw [aeval_X]
    exact ht i
  let h := map_denominators (aeval t) hh
  let f : torus k x →ₐ[k] R := IsLocalization.liftAlgHom h
  have hf (i) : f (coord k x i) = t i := by
    have hu : algebraMap (MvPolynomial (Fin n) k) (torus k x) (X i) = coord k x i :=
      aeval_X _ _
    rw [← hu]
    exact (IsLocalization.lift_eq (S:=torus k x) h (X i)).trans (aeval_X _ _)
  exact ⟨f,hf,fun _ hg => ring_ext hi fun i => (hg i).trans (hf i).symm⟩

end

end Septic.Torus
