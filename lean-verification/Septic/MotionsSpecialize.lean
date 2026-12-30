import Septic.MotionsImageProduct

/-! Записка 61. §4. Полином Ψ и его дискриминант Δ определены над M[u]. Формулы применимы и в разветвлённых слоях. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}

noncomputable def psi (n : ℕ) (f P : M[X]) : Polynomial (M[X]) :=
  ∑ j ∈ Finset.range (n+1), C (symmetricLift f (image_symmetric n P j)) * X^j

noncomputable def branchDelta (n : ℕ) (f P : M[X]) : M[X] :=
  symmetricLift f (delta_symmetric n P)

namespace Family
variable (h : Family k n m f)
include h

theorem specialize_psi (ht : t ≠ 1) (hx : Finset.univ.val.map x = (pencilPoly n f t).roots)
    (P : M[X]) : (psi n f P).map (aeval (1-t)⁻¹).toRingHom =
      factorPoly (fun i => aeval (x i) P) := by
  let y := fun i => aeval (x i) P
  have hd : (factorPoly y).natDegree = n := by
    rw [factorPoly,natDegree_finset_prod_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]
  refine Eq.trans ?_ (as_sum_range_C_mul_X_pow' (factorPoly y) (n:=n+1) (by omega)).symm
  rw [psi,Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
  congr 2
  change aeval (1-t)⁻¹ (symmetricLift f _) = _
  rw [specialize_symmetric _ (h.vieta_pencil ht hx)]
  change (MvPolynomial.aeval x).toRingHom _ = _
  rw [← coeff_map,map_factorPoly]
  change (factorPoly (MvPolynomial.aeval x ∘ formalValues n P)).coeff j = _
  rw [eval_values]

theorem specialize_delta (ht : t ≠ 1) (hx : Finset.univ.val.map x = (pencilPoly n f t).roots)
    (P : M[X]) : aeval (1-t)⁻¹ (branchDelta n f P) =
      squareDelta (fun i => aeval (x i) P) := by
  rw [branchDelta,specialize_symmetric _ (h.vieta_pencil ht hx)]
  change (MvPolynomial.aeval x).toRingHom _ = _
  rw [map_squareDelta]
  change squareDelta (MvPolynomial.aeval x ∘ formalValues n P) = _
  rw [eval_values]

end Family

end Septic.Motions
