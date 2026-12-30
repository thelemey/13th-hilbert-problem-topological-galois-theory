import Septic.QuarticMotionScale
import Septic.QuarticMotionPolynomial

/-! Записка 62. §3. Столкновение пары входов при сохранении отношений разностей выходов. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}

variable {i j : Label} {p : Fin 4 → M} {b : Fin 4 → Resid V}

def FixedRatios (V : ValuationSubring M) (x : Label → M) (i j : Label) : Prop :=
  ∀ l, ∃ r : V, x l - x i = r.val * (x j - x i)

theorem FixedRatios.scale (h : FixedRatios V x i j) (c : M) :
    FixedRatios V (fun l => c*x l) i j := by
  intro l
  obtain ⟨r,hr⟩ := h l
  refine ⟨r,?_⟩
  rw [← mul_sub,← mul_sub,hr]
  ring

theorem FixedRatios.reduce (h : FixedRatios V x i j)
    (hx : ∀ l, Reduces V (x l) (q l)) (he : q i = q j) : ∀ l, q l = q i := by
  intro l
  obtain ⟨r,hr⟩ := h l
  have hh := (hx l).sub (hx i)
  have ht : Reduces V (r.val : M) (IsLocalRing.residue V r) := ⟨r,rfl,rfl⟩
  rw [hr] at hh
  have hu := hh.unique (ht.mul ((hx j).sub (hx i)))
  rw [he,sub_self,mul_zero] at hu
  exact (sub_eq_zero.mp hu).trans he.symm

theorem reduce_poly (h : ∀ m, Reduces V (p m) (b m))
    {a : M} {t : Resid V} (ha : Reduces V a t) :
    Reduces V (eval a (poly p)) (eval t (poly b)) := by
  simp only [poly,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  exact ((((h 0).mul (ha.pow 4)).add ((h 1).mul (ha.pow 3))).add
    ((h 2).mul (ha.pow 2))).add ((h 3).mul ha)

theorem constant_limit {d : M}
    (h : FixedRatios V (fun l => eval (x l) (quartic u v w)) i j)
    (hx : ∀ l, Reduces V (c*x l) (q l)) (he : q i = q j)
    (hb : ∀ m, Reduces V (d * rescale c u v w m) (b m)) :
    ∀ l, eval (q l) (poly b) = eval (q i) (poly b) := by
  have hp (l) : Reduces V (d*c^4 * eval (x l) (quartic u v w)) (eval (q l) (poly b)) := by
    rw [← poly_scale]
    exact reduce_poly hb (hx l)
  exact (h.scale (d*c^4)).reduce (q:=fun l => eval (q l) (poly b)) hp (congrArg (fun z =>
    eval z (poly b)) he)

end Septic.QuarticMotion
