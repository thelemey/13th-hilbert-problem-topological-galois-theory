import Septic.MotionsOrbitFinite

/-! Записка 61. §6. Свойства конечной системы проективных координат на орбитах. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]
variable {S : Finset (MvPolynomial (Fin n) k)}

noncomputable def orbitValues (S : Finset (MvPolynomial (Fin n) k)) (x : Fin n → M) (p : S) :=
  aeval x p.val

theorem OrbitCoordinates.base_free [Infinite k] (h : OrbitCoordinates G i S) (hx : Varies x) :
    ∃ p : S, orbitValues S x p ≠ 0 := by
  by_contra! hz
  obtain ⟨v,hv⟩ := hx.base_free k G i
  have he := h.extend (x:=x) (y:=x) (c:=0) (fun P hp => by
    rw [zero_mul];exact hz ⟨P,hp⟩) v
  exact hv (he.trans (zero_mul _))

theorem OrbitCoordinates.affine (h : OrbitCoordinates G i S) (x : Fin n → M)
    (a b : M) (p : S) : orbitValues S (fun l => a*x l+b) p =
      a ^ Fintype.card G * orbitValues S x p := by
  obtain ⟨v,hv⟩ := h.1 p.property
  unfold orbitValues
  rw [← hv,eval_orbit_section,eval_orbit_section,orbit_affine]

theorem OrbitCoordinates.invariant (h : OrbitCoordinates G i S) (x : Fin n → M)
    (g : G) (p : S) : orbitValues S (x ∘ g.val) p = orbitValues S x p := by
  obtain ⟨v,hv⟩ := h.1 p.property
  unfold orbitValues
  rw [← hv,eval_orbit_section,eval_orbit_section,orbit_invariant]

theorem OrbitCoordinates.separate [Infinite k] [Infinite M] (h : OrbitCoordinates G i S)
    (hx : Varies x) (hy : Varies y) :
    (∃ c : M, c ≠ 0 ∧ ∀ p : S, orbitValues S y p = c * orbitValues S x p) ↔
      SameOrbit G x y := by
  constructor
  · rintro ⟨c,hc,he⟩
    exact (orbit_separate (G:=G) (i:=i) (k:=k) hx hy).mp
      ⟨c,hc,h.extend (fun p hp => he ⟨p,hp⟩)⟩
  rintro ⟨g,a,b,ha,hg⟩
  refine ⟨a ^ Fintype.card G,pow_ne_zero _ ha,fun p => ?_⟩
  rw [← h.invariant y g,show y ∘ g.val = fun l => a*x l+b from funext hg,h.affine]

end Septic.Motions
