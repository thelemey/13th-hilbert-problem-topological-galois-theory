import Septic.MotionsOrbitProjective
import Septic.MotionsFormsBaseChange

/-! Записка 61. §6. Добавление нулевой координаты к решению над расширением констант. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]
variable {S : Finset (MvPolynomial (Fin n) k)}

variable {B : Finset (MvPolynomial S k)}

theorem OrbitEquations.based_ker [Infinite k] (hb : OrbitEquations S B)
    (h : OrbitCoordinates G i S) {u : S → M} (hu : ∀ Q ∈ B, aeval u Q = 0) :
    RingHom.ker (aeval (R:=k) (basedForms i S)) ≤ RingHom.ker (aeval (R:=k) (withOrigin u)) := by
  intro P hp
  let Q : MvPolynomial S k := aeval (withOrigin X) P
  have he : aeval u Q = aeval (withOrigin u) P := by
    have hc : (aeval u).comp (aeval (R:=k) (withOrigin (X (R:=k) (σ:=S)))) =
        aeval (R:=k) (withOrigin u) := by
      ext (_|p) <;> simp [withOrigin]
    exact DFunLike.congr_fun hc P
  rw [RingHom.mem_ker,← he]
  apply RingHom.mem_ker.mp (hb.ker hu _)
  rw [RingHom.mem_ker]
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  change aeval x (aeval (R:=k) (fun p : S => p.val) Q) = 0
  rw [eval_orbit_comp]
  unfold Q
  rw [eval_with_origin]
  let z := fun l => 1*x l+(-x i)
  have hc : (aeval z).comp (aeval (R:=k) (basedForms i S)) =
      aeval (R:=k) (withOrigin (orbitValues S x)) := by
    ext (_|p)
    · simp [basedForms,z,withOrigin]
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    change orbitValues S z p = orbitValues S x p
    unfold z
    rw [h.affine,one_pow,one_mul]
  rw [← hc,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]

theorem OrbitCoordinates.based_finite [IsAlgClosed M] [Infinite k] (h : OrbitCoordinates G i S) :
    let H := fun j => MvPolynomial.map (algebraMap k M) (basedForms i S j)
    Module.Finite (Algebra.adjoin M (Set.range H)) (MvPolynomial (Fin n) M) := by
  let d : Option S → ℕ := fun o => o.elim 1 (fun _ => Fintype.card G)
  refine forms_finite (d:=d) ?_ ?_ ?_
  · intro x hx
    simp only [aeval_map_algebraMap] at hx
    have hi : x i = 0 := by simpa [basedForms] using hx none
    funext l
    change x l = 0
    rw [← hi]
    by_contra hl
    obtain ⟨p,hp⟩ := h.base_free (show Varies x from ⟨i,l,hl⟩)
    exact hp (hx (some p))
  · rintro (_|p)
    · exact Nat.one_pos
    · exact Fintype.card_pos
  intro o
  apply IsHomogeneous.map
  cases o with
  | none => exact isHomogeneous_X _ _
  | some p => exact h.homogeneous p.property

theorem OrbitEquations.geometric [IsAlgClosed M] [Infinite k] (hb : OrbitEquations S B)
    (h : OrbitCoordinates G i S) (u : S → M) (hu : u ≠ 0) :
    (∀ Q ∈ B, aeval u Q = 0) ↔ ∃ x : Fin n → M, Varies x ∧ orbitValues S x = u := by
  constructor
  · intro he
    obtain ⟨x,hx⟩ := lift_polynomial_point h.based_finite
      (forms_base_change (hb.based_ker h he))
    simp only [aeval_map_algebraMap] at hx
    have hz : orbitValues S x = u := funext fun p => hx (some p)
    exact ⟨x,h.nonzero (hz.symm ▸ hu),hz⟩
  rintro ⟨x,_,rfl⟩
  exact hb.vanish x

end Septic.Motions
