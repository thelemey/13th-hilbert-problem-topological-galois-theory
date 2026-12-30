import Septic.MotionsOrbitImage

/-! Записка 61. §6. Действие перестановок с повторным выбором начала отсчёта. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}

noncomputable def basedPull (i : Fin n) (g : G) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun l => X (g.val l) - X (g.val i)

def OrbitFixed (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (P : MvPolynomial (Fin n) k) : Prop := ∀ g : G, basedPull i g P = P

theorem basedPull_comp (i : Fin n) (g h : G) (P : MvPolynomial (Fin n) k) :
    basedPull i g (basedPull i h P) = basedPull i (g*h) P := by
  have he : (basedPull (k:=k) i g).comp (basedPull i h) = basedPull i (g*h) := by
    ext l
    simp only [basedPull,AlgHom.comp_apply,aeval_X,map_sub,sub_sub_sub_cancel_right]
    rfl
  exact DFunLike.congr_fun he P

theorem basedPull_homogeneous (i : Fin n) (g : G) (hp : P.IsHomogeneous a) :
    (basedPull i g P).IsHomogeneous a := by
  simpa only [one_mul] using hp.aeval (fun l => X (g.val l) - X (g.val i) :
      Fin n → MvPolynomial (Fin n) k)
    (fun _ => (homogeneousSubmodule (Fin n) k 1).sub_mem
      (isHomogeneous_X _ _) (isHomogeneous_X _ _))

theorem OrbitFixed.mul (hp : OrbitFixed G i P) (hq : OrbitFixed G i Q) :
    OrbitFixed G i (P*Q) := fun g => by rw [map_mul,hp g,hq g]

theorem OrbitCoordinates.fixed [Infinite k] (h : OrbitCoordinates G i S) (p : S) :
    OrbitFixed G i p.val := by
  intro g
  apply MvPolynomial.funext
  intro x
  change aeval x (basedPull i g p.val) = aeval x p.val
  unfold basedPull
  rw [comp_aeval_apply]
  simp only [map_sub,aeval_X]
  have he := h.affine (x ∘ g.val) 1 (-(x (g.val i))) p
  simp only [one_mul,one_pow,Function.comp_apply,← sub_eq_add_neg] at he
  exact he.trans (h.invariant x g p)

end Septic.Motions
