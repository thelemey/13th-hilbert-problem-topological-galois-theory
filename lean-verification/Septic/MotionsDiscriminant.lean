import Septic.MotionsPsi
import Septic.MotionsInjective

/-! Записка 61. §4. Различность всех значений B над общей точкой и ненулевой дискриминант. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}

namespace Family
variable [CharZero M] (h : Family k n m f)
include h

theorem distinct_values [IsAlgClosed Ω] (hz : Transcendental M z) (hp : 0 < P.natDegree)
    (hx : Finset.univ.val.map x = (pencilPoly n f (aeval z f / z^n)).roots) :
    Function.Injective (fun i => aeval (x i) P) := by
  let t := aeval z f / z^n
  letI : CharZero M⟮t⟯ := charZero_of_injective_algebraMap (algebraMap M M⟮t⟯).injective
  have he : (minpoly M⟮t⟯ (aeval z P)).map (algebraMap M⟮t⟯ Ω) =
      factorPoly (fun i => aeval (x i) P) := by
    rw [← h.psi_minpoly hz hp,map_psiAt,h.specialize_psi (h.pencil_generic hz).1 hx]
  have hi := minpoly.ne_zero_iff.mp
    (ne_zero_of_natDegree_gt ((h.pos.trans h.lt).trans_eq (h.image_degree hz hp).symm))
  apply Separable.injective_of_prod_X_sub_C
  rw [← factorPoly,← he]
  exact (minpoly.irreducible hi).separable.map

theorem generic_delta [IsAlgClosed Ω] (hz : Transcendental M z) (hp : 0 < P.natDegree) :
    aeval (1 - aeval z f / z^n)⁻¹ (branchDelta n f P) ≠ 0 := by
  have ht := (h.pencil_generic hz).1
  obtain ⟨x,hx⟩ := h.enumerate_pencil ht
  rw [h.specialize_delta ht hx,squareDelta]
  exact pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr (h.distinct_values hz hp hx))

theorem delta_nonzero (hp : 0 < P.natDegree) : branchDelta n f P ≠ 0 := by
  obtain ⟨Ω,_,_,_,_,z,hz⟩ := variable_exists M
  intro he
  exact h.generic_delta hz hp (by rw [he,map_zero])

end Family

end Septic.Motions
