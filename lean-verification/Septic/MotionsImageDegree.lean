import Septic.MotionsRationalJoint

/-! Записка 61. §4. Степень минимального многочлена образа над полем первого отображения. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}

namespace Family
variable (h : Family k n m f)
include h

theorem first_transcendental (hz : Transcendental M z) :
    Transcendental M (aeval z f / z^n) := by
  have ht : Transcendental M z⁻¹ := fun ha => hz (by simpa using ha.inv)
  have hd : 0 < f.reverse.natDegree := (h.pos.trans h.lt).trans_le
    (le_natDegree_of_ne_zero (by rw [h.reverse_top];exact one_ne_zero))
  have he := generic_value ht hd
  rwa [reversed_input (show z ≠ 0 from fun e => hz (e.symm ▸ isAlgebraic_zero)),h.degree] at he

theorem image_degree [CharZero M] [IsAlgClosed Ω] (hz : Transcendental M z) (hp : 0 < P.natDegree) :
    (minpoly M⟮aeval z f / z^n⟯ (aeval z P)).natDegree = n := by
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap M Ω).injective
  let K := M⟮aeval z f / z^n⟯
  have hj := h.joint hz hp
  rw [← adjoin_simple_adjoin_simple] at hj
  have he : K⟮aeval z P⟯ = K⟮z⟯ := le_antisymm
    (adjoin_simple_le_iff.mpr (eval_mem K z P)) (adjoin_simple_le_iff.mpr hj)
  have hd : finrank K K⟮aeval z P⟯ = n := by rw [he];exact h.first_degree hz
  letI : FiniteDimensional K K⟮aeval z P⟯ :=
    FiniteDimensional.of_finrank_pos (hd.symm ▸ h.pos.trans h.lt)
  have hi : IsIntegral K (aeval z P) :=
    (IsIntegral.of_finite K (⟨_,mem_adjoin_simple_self K (aeval z P)⟩ : K⟮aeval z P⟯)).algebraMap
  rwa [IntermediateField.adjoin.finrank hi] at hd

end Family

end Septic.Motions
