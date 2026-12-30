import Septic.MotionsTangentKernel

/-! Записка 61. §6. Ограничение на ядро через деление линеаризации на исходный многочлен. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}

theorem restricted_bound {W : Type} [AddCommGroup W] [Module M W]
    (B : W →ₗ[M] (Fin n → M)) (A : W →ₗ[M] M[X])
    (hf : f ≠ 0) (hn : f.natDegree = n) (hd : ∀ w, (A w).natDegree ≤ d)
    (hi : Function.Injective A) (hh : ∀ w, B w = 0 → f ∣ A w) :
    finrank M (LinearMap.ker B) ≤ d+1-n := by
  let V := LinearMap.ker B
  exact quotient_bound hf hn (L:=A.comp V.subtype) (d:=d)
    (fun w => hd w.val) (fun w => hh w.val w.property) (hi.comp Subtype.val_injective)

variable [CharZero M]

theorem Family.tangent_bound (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d) :
    finrank M (LinearMap.ker (tangent k x d)) ≤ m+d+1-n := by
  apply restricted_bound (tangent k x d) (tangentPoly k n d f) h.monic.ne_zero h.degree
    (h.tangent_degree hd) (h.tangent_injective d)
  intro v hv
  exact h.tangent_divides (D:=v.1) (Q:=v.2.val) hi hx (fun i => congrFun hv i)

end Septic.Motions
