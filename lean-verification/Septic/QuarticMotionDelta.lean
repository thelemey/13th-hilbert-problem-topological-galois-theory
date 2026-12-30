import Septic.QuarticMotionAlternatingJet

/-! Записка 62. §5. Формула (7) для квадратного корня дискриминанта. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
open MvPolynomial

noncomputable def orientation {R : Type} [CommRing R] (x : Label → R) :=
  (Matrix.vandermonde x).det

theorem orientation_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Label → R) : f (orientation x) = orientation (f ∘ x) := by
  unfold orientation
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

theorem orientation_swap {R : Type} [CommRing R] (x : Label → R) (i j : Label) (hij : i ≠ j) :
    orientation (x ∘ Equiv.swap i j) = -orientation x := by
  have he : Matrix.vandermonde (x ∘ Equiv.swap i j) =
      (Matrix.vandermonde x).submatrix (Equiv.swap i j) id := by
    ext l m
    rfl
  rw [orientation,he,Matrix.det_permute,Equiv.Perm.sign_swap hij]
  simp [orientation]

noncomputable def vandermondePoly (k : Type) [Field k] :=
  orientation (MvPolynomial.X : Label → MvPolynomial Label k)

theorem vandermonde_rename (i j : Label) (hij : i ≠ j) :
    rename (Equiv.swap i j) (vandermondePoly k) = -vandermondePoly k := by
  let f := (rename (R:=k) (Equiv.swap i j)).toRingHom
  let x := (MvPolynomial.X : Label → MvPolynomial Label k)
  have he : f ∘ x = x ∘ Equiv.swap i j := by ext1 l; simp [f,x]
  change f (orientation x) = -orientation x
  rw [orientation_map,he,orientation_swap _ _ _ hij]

theorem vandermonde_eval (X : Label → M) : aeval X (vandermondePoly k) = delta X := by
  let f := (aeval X (R:=k)).toRingHom
  let x := (MvPolynomial.X : Label → MvPolynomial Label k)
  have he : f ∘ x = X := by ext1 l; simp [f,x]
  change f (orientation x) = orientation X
  rw [orientation_map,he]

theorem delta_jet [CharZero k] (hr : OverBase V r)
    (h : ∀ i, Jet r c (X i) (t i) (d i)) (hc : (univ.image (r ∘ t)).card = 4) :
    Jet r c (delta X) 0 0 := by
  rw [← vandermonde_eval (k:=k)]
  exact alternating_jet hr h hc _ vandermonde_rename

end Septic.QuarticMotion
