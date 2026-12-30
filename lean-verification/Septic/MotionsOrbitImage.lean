import Septic.MotionsOrbitCone
import Mathlib.Algebra.MvPolynomial.Funext

/-! Записка 61. §6. Уравнения конуса образа и подъём каждой его точки. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]
variable {S : Finset (MvPolynomial (Fin n) k)}

theorem eval_with_origin {J : Type} (P : MvPolynomial (Option J) k) (y : J → k) :
    aeval y (aeval (withOrigin (X (R:=k) (σ:=J))) P) = aeval (withOrigin y) P := by
  have he : (aeval y).comp (aeval (R:=k) (withOrigin (X (R:=k) (σ:=J)))) =
      aeval (R:=k) (withOrigin y) := by
    ext (_|p) <;> simp [withOrigin]
  exact DFunLike.congr_fun he P

theorem OrbitCoordinates.image [IsAlgClosed k] [Infinite k] (h : OrbitCoordinates G i S)
    (y : S → k) :
    (∃ x : Fin n → k, orbitValues S x = y) ↔
      ∀ P : MvPolynomial S k, (∀ x : Fin n → k, aeval (orbitValues S x) P = 0) →
        aeval y P = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ P hP
    exact hP x
  intro hy
  suffices RingHom.ker (aeval (R:=k) (basedForms i S)) ≤ RingHom.ker (aeval (withOrigin y)) by
    obtain ⟨x,_,hx⟩ := (h.based_image y).mpr this
    exact ⟨x,hx⟩
  intro P hp
  rw [RingHom.mem_ker,← eval_with_origin]
  apply hy
  intro x
  rw [eval_with_origin]
  let z := fun l => 1*x l+(-x i)
  have he : (aeval z).comp (aeval (R:=k) (basedForms i S)) =
      aeval (R:=k) (withOrigin (orbitValues S x)) := by
    ext o
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    cases o with
    | none => simp [basedForms,z,withOrigin]
    | some p =>
      change orbitValues S z p = orbitValues S x p
      unfold z
      rw [h.affine,one_pow,one_mul]
  rw [← he,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]

theorem eval_orbit_comp (S : Finset (MvPolynomial (Fin n) k)) (x : Fin n → M)
    (P : MvPolynomial S k) :
    aeval x (aeval (R:=k) (fun p : S => p.val) P) = aeval (orbitValues S x) P := by
  have he : (aeval x).comp (aeval (R:=k) (fun p : S => p.val)) =
      aeval (R:=k) (orbitValues S x) := by
    ext p
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun he P

theorem OrbitCoordinates.relations [IsAlgClosed k] [Infinite k] (h : OrbitCoordinates G i S)
    (y : S → k) :
    (∃ x : Fin n → k, orbitValues S x = y) ↔
      ∀ P : MvPolynomial S k, aeval (R:=k) (fun p : S => p.val) P = 0 → aeval y P = 0 := by
  rw [h.image]
  constructor
  · intro hy P hp
    apply hy
    intro x
    rw [← eval_orbit_comp,hp,map_zero]
  intro hy P hp
  apply hy
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  change aeval x (aeval (R:=k) (fun p : S => p.val) P) = 0
  rw [eval_orbit_comp,hp]

end Septic.Motions
