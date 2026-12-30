import Septic.MotionsRationalJoint
import Septic.MotionsInjective

/-! Записка 61. §8. Нулевое ядро линеаризации для пары взаимно простых многочленов. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

theorem Distinct.lift {A : Type} [Field A] [Algebra M A] (h : Distinct P Q) :
    Distinct (P.map (algebraMap M A)) (Q.map (algebraMap M A)) := by
  obtain ⟨v,w,hvw⟩ := h
  refine ⟨algebraMap M A v,algebraMap M A w,?_⟩
  simp only [eval_map,eval₂_at_apply,← map_mul]
  exact (algebraMap M A).injective.ne hvw

variable [CharZero M]
namespace Family
variable (h : Family k n m f)
include h

theorem closed_rational_kernel [IsAlgClosed M] (hn : n.Prime) (hs : Distinct P Q)
    (hc : IsCoprime P Q) (hp : P.natDegree < n) (hq : Q.natDegree < n)
    (he : flow D n f P * Q = P * flow D n f Q) : D = 0 := by
  obtain ⟨Ω,_,_,_,_,z,ht⟩ := variable_exists M
  exact h.detect_joint ht (Presented.invariant _ hc he (hs.denom ht))
    (h.rational_joint ht hn hs hp hq)

theorem rational_kernel (hn : n.Prime) (hs : Distinct P Q)
    (hc : IsCoprime P Q) (hp : P.natDegree < n) (hq : Q.natDegree < n)
    (he : flow D n f P * Q = P * flow D n f Q) : D = 0 := by
  let A := AlgebraicClosure M
  obtain ⟨d,hd⟩ := extend_algebraic (M:=A) D
  have hc' := (Polynomial.isCoprime_map (algebraMap M A)).mpr hc
  have hz : d = 0 := (h.lift (A:=A)).closed_rational_kernel hn hs.lift hc'
    (by rwa [natDegree_map]) (by rwa [natDegree_map]) (by
      rw [lift_flow (D:=D) hd,lift_flow (D:=D) hd,← Polynomial.map_mul,← Polynomial.map_mul,he])
  apply Derivation.ext
  intro x
  apply (algebraMap M A).injective
  rw [← hd,hz,Derivation.zero_apply,Derivation.zero_apply,map_zero]

end Family

end Septic.Motions
