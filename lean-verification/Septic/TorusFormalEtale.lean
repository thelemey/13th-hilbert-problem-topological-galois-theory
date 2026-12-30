import Septic.TorusSquareMaps
import Septic.TorusLiftSquare

/-! Записка 57. §2. Формальная этальность на торе через единственность подъёма всех обратимых квадратных корней. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hj : AlgebraicIndependent k y)
    [Algebra (torus k x) (torus k y)] [IsScalarTower k (torus k x) (torus k y)]
    (hs : ∀ i, algebraMap (torus k x) (torus k y) (coord k x i) = coord k y i ^ 2)
    {R : Type} [CommRing R] [Algebra (torus k x) R]

include hi hj hs

theorem formal_etale [CharZero k] :
    Algebra.FormallyEtale (torus k x) (torus k y) := by
  constructor
  intro C _ _ I hI
  let A := torus k x
  let B := torus k y
  let q := Ideal.Quotient.mkₐ A I
  have h₂ : IsUnit (2:C) := by
    have hu := (isUnit_iff_ne_zero.mpr (show (2:k) ≠ 0 by norm_num)).map
      ((algebraMap A C).comp (algebraMap k A))
    rwa [map_ofNat _ 2] at hu
  constructor
  · intro f g he
    apply square_map_ext f g hj
    intro i
    have hh : q (f (coord k y i)) = q (g (coord k y i)) :=
      DFunLike.congr_fun he (coord k y i)
    exact unique_square hI h₂ (((coord_unit hj i).map g).map q) hh rfl
      ((map_square hs f i).trans (map_square hs g i).symm)
  intro g
  have hu (i) : IsUnit (g (coord k y i)) := (coord_unit hj i).map g
  have ha (i) : g (coord k y i) ^ 2 = Ideal.Quotient.mk I (algebraMap A C (coord k x i)) := by
    rw [map_square hs g]
    exact (q.commutes (coord k x i)).symm
  choose t ht using fun i => (lift_square hI h₂ (hu i) (ha i)).exists
  have hv (i) : IsUnit (t i) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (I:=I) ⟨2,hI⟩).mp
    rw [(ht i).1]
    exact hu i
  obtain ⟨f,hf⟩ := square_map hi hj hs t hv (fun i => (ht i).2)
  refine ⟨f,square_map_ext _ _ hj fun i => ?_⟩
  change Ideal.Quotient.mk I (f (coord k y i)) = _
  rw [hf]
  exact (ht i).1

end Septic.Torus
