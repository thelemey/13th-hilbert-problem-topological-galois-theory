import Septic.MotionsDetect
import Septic.MotionsReverse
import Septic.MotionsLift
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Записка 61. §§3–5. Инъективность полиномиальной линеаризации над исходным полем, включая произвольную алгебраическую смену базы. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable [CharZero M] {w : M}

omit [CharZero M] in
theorem variable_exists (M : Type) [Field M] [CharZero M] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra M Ω) (_ : CharZero Ω)
      (_ : IsAlgClosed Ω) (z : Ω), Transcendental M z := by
  let T := RatFunc M
  let Ω := AlgebraicClosure T
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap M Ω).injective
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,inferInstance,algebraMap T Ω RatFunc.X,?_⟩
  exact (transcendental_algebraMap_iff (algebraMap T Ω).injective).mpr RatFunc.transcendental_X

theorem Family.closed_kernel [IsAlgClosed M] (h : Family k n m f)
    (hp : 0 < P.natDegree) (he : flow D n f P = 0) : D = 0 := by
  obtain ⟨Ω,_,_,_,_,z,ht⟩ := variable_exists M
  have ha : Presented (flow D n f) (critical n f) z (aeval z P) := by
    have hh : flow D n f 1 = 0 := by simp [flow_apply]
    have hs := Stable.eigen (L:=0) (he.trans (zero_mul P).symm)
      (hh.trans (zero_mul _).symm) (critical n f)
    exact ⟨_,_,hs,P,by simp,1,by simp,by simp,by simp⟩
  exact h.detect_joint ht ha (h.joint ht hp)

theorem Family.kernel (h : Family k n m f) (hp : 0 < P.natDegree)
    (he : flow D n f P = 0) : D = 0 := by
  let A := AlgebraicClosure M
  obtain ⟨d,hd⟩ := extend_algebraic (M:=A) D
  have hp' : 0 < (P.map (algebraMap M A)).natDegree := by rw [natDegree_map];exact hp
  have hz : d = 0 := (h.lift (A:=A)).closed_kernel hp' (by
    rw [lift_flow (D:=D) hd,he,Polynomial.map_zero])
  apply Derivation.ext
  intro x
  apply (algebraMap M A).injective
  rw [← hd,hz,Derivation.zero_apply,Derivation.zero_apply,map_zero]

end Septic.Motions
