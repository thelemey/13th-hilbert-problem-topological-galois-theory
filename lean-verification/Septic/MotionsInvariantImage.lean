import Septic.MotionsInvariantSeparation
import Septic.MotionsOrbitBaseChange

/-! Записка 61. §6. Геометрические точки образа полной системы инвариантов. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}

variable {B : Finset (MvPolynomial S k)}

theorem FullSystem.based_ker (h : FullSystem G i D S) (hb : OrbitEquations S B)
    {u : S → M} (hu : ∀ Q ∈ B, aeval u Q = 0) :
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
  have hc : (aeval (fun p : S => p.val)).comp (aeval (R:=k) (withOrigin (X (R:=k) (σ:=S)))) =
      (basedPull i (1:G)).comp (aeval (R:=k) (basedForms i S)) := by
    ext (_|p)
    · simp [withOrigin,basedForms,basedPull]
    simp only [AlgHom.comp_apply,withOrigin,basedForms,aeval_X,(h.1 p.property).1 (1:G)]
  rw [RingHom.mem_ker]
  change ((aeval (fun p : S => p.val)).comp (aeval (R:=k) (withOrigin X))) P = 0
  rw [hc,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]

theorem FullSystem.based_finite [IsAlgClosed M] [Infinite k] (h : FullSystem G i (Fintype.card G * e) S) (he : 0 < e) :
    let H := fun j => MvPolynomial.map (algebraMap k M) (basedForms i S j)
    Module.Finite (Algebra.adjoin M (Set.range H)) (MvPolynomial (Fin n) M) := by
  let d : Option S → ℕ := fun o => o.elim 1 (fun _ => Fintype.card G * e)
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
    · exact Nat.mul_pos Fintype.card_pos he
  intro o
  apply IsHomogeneous.map
  cases o with
  | none => exact isHomogeneous_X _ _
  | some p => exact (h.1 p.property).2

theorem FullSystem.geometric [IsAlgClosed M] [Infinite k]
    (h : FullSystem G i (Fintype.card G * e) S) (he : 0 < e) (hb : OrbitEquations S B)
    (u : S → M) :
    (∀ Q ∈ B, aeval u Q = 0) ↔ ∃ x : Fin n → M, x i = 0 ∧ orbitValues S x = u := by
  constructor
  · intro hu
    obtain ⟨x,hx⟩ := lift_polynomial_point (h.based_finite he)
      (forms_base_change (h.based_ker hb hu))
    simp only [aeval_map_algebraMap] at hx
    exact ⟨x,by simpa [basedForms,withOrigin] using hx none,funext fun p => hx (some p)⟩
  rintro ⟨x,_,rfl⟩
  exact hb.vanish x

end Septic.Motions
