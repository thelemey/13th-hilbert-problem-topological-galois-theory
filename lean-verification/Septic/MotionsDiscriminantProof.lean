import Septic.MotionsFixedDelta
import Septic.MotionsTheoremOne

/-! Записка 61. §§3–5. Полная цепочка доказательства оценки (1) через дискриминант. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

namespace Family
variable [CharZero M] (h : Family k n m f)
include h

theorem kernel_by_delta (hp : 0 < P.natDegree) (ho : flow D n f P = 0) : D = 0 := by
  let A := AlgebraicClosure M
  obtain ⟨d,hd⟩ := extend_algebraic (M:=A) D
  have hp' : 0 < (P.map (algebraMap M A)).natDegree := by rw [natDegree_map];exact hp
  have ho' : flow d n (f.map (algebraMap M A)) (P.map (algebraMap M A)) = 0 := by
    rw [lift_flow (D:=D) hd,ho,Polynomial.map_zero]
  have ha := h.lift (A:=A)
  have he := ha.detect_delta hp' (ha.fixed_delta hp' ho')
  apply Derivation.ext
  intro a
  apply (algebraMap M A).injective
  rw [← hd,he,Derivation.zero_apply,Derivation.zero_apply,map_zero]

theorem bound_by_delta {x : Fin n → M} {i j : Fin n} (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hp : 0 < P.natDegree)
    (hj : values x P j ≠ values x P i) :
    min m (n-1-P.natDegree) ≤ affRank k (values x P) i j := by
  let B := normalize x P i j
  have hb : 0 < B.natDegree := by unfold B; rwa [normalize_degree hj]
  have hm : Function.Injective (motion k f x B) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun D hd => Subtype.ext (h.kernel_by_delta hb (D:=D.val) hd)
  have ht := (h.estimate (motion k f x B) (fun D => h.flow_bound D.val B)
    (h.motion_divides hi hx B) hm).1
  unfold B at ht
  rwa [normalize_values,normalize_degree hj] at ht

end Family

end Septic.Motions
