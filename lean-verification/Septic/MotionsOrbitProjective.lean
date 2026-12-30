import Septic.MotionsOrbitImage
import Septic.MotionsFormsRelations

/-! Записка 61. §6. Проективный образ задан конечной системой однородных уравнений с простым идеалом. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]
variable {S : Finset (MvPolynomial (Fin n) k)}

def OrbitEquations (S : Finset (MvPolynomial (Fin n) k)) (B : Finset (MvPolynomial S k)) : Prop :=
  (↑B : Set (MvPolynomial S k)) ⊆ formRelations (fun p : S => p.val) ∧
  Ideal.span (↑B : Set (MvPolynomial S k)) = RingHom.ker (aeval (R:=k) (fun p : S => p.val))

variable {B : Finset (MvPolynomial S k)}

theorem OrbitCoordinates.equations (h : OrbitCoordinates G i S) :
    ∃ B, OrbitEquations S B :=
  finite_relations Fintype.card_pos (fun p => h.homogeneous p.property)

theorem OrbitEquations.prime (hb : OrbitEquations S B) :
    (Ideal.span (↑B : Set (MvPolynomial S k))).IsPrime := by
  rw [hb.2]
  exact RingHom.ker_isPrime _

theorem OrbitEquations.homogeneous (hb : OrbitEquations S B) :
    ∀ Q ∈ B, ∃ m, Q.IsHomogeneous m :=
  fun _ hQ => (hb.1 hQ).1

theorem OrbitEquations.vanish (hb : OrbitEquations S B) (x : Fin n → M) :
    ∀ Q ∈ B, aeval (orbitValues S x) Q = 0 := by
  intro Q hQ
  rw [← eval_orbit_comp,(hb.1 hQ).2,map_zero]

theorem OrbitEquations.ker (hb : OrbitEquations S B) {u : S → M}
    (hu : ∀ Q ∈ B, aeval u Q = 0) :
    RingHom.ker (aeval (R:=k) (fun p : S => p.val)) ≤ RingHom.ker (aeval (R:=k) u) := by
  rw [← hb.2]
  exact Ideal.span_le.mpr fun _ hQ => RingHom.mem_ker.mpr (hu _ hQ)

theorem OrbitCoordinates.nonzero (h : OrbitCoordinates G i S) (hx : orbitValues S x ≠ 0) :
    Varies x := by
  by_contra hn
  apply hx
  have he : x = fun l => 0*x l+x i := by
    funext l
    rw [zero_mul,zero_add]
    exact by_contra fun hl => hn ⟨i,l,hl⟩
  funext p
  conv_lhs => rw [he,h.affine,zero_pow Fintype.card_pos.ne',zero_mul]
  rfl

theorem OrbitEquations.projective [IsAlgClosed k] [Infinite k] (hb : OrbitEquations S B)
    (h : OrbitCoordinates G i S) (u : S → k) (hu : u ≠ 0) :
    (∀ Q ∈ B, aeval u Q = 0) ↔ ∃ x : Fin n → k, Varies x ∧ orbitValues S x = u := by
  constructor
  · intro he
    obtain ⟨x,rfl⟩ := (h.relations u).mpr fun Q hQ =>
      RingHom.mem_ker.mp (hb.ker he (RingHom.mem_ker.mpr hQ))
    exact ⟨x,h.nonzero hu,rfl⟩
  rintro ⟨x,_,rfl⟩
  exact hb.vanish x

end Septic.Motions
