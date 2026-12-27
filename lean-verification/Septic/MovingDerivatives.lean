import Septic.DerivativeDifference
import Septic.VelocityPolynomial
import Septic.FreePlanes

/-! Записка 47. Частные производные с неподвижными правыми
метками являются свободными членами полных производных. -/
namespace Septic.Diagram
variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [Algebra M N] [IsScalarTower k M N] {d : Fin 3 → Derivation k M M}
    {δ : Fin 3 → Derivation k N N} {v : Label → N} {a b c u : M}
    {x T : Label → M} {U W : Form M} {z : Row M}
open Sample

def GradientLift (d : Fin 3 → Derivation k M M) (δ : Fin 3 → Derivation k N N) (v : Label → N) :=
  ∀ y i, AtRest v (δ i (algebraMap M N y)) (d i y)

theorem moving_derivatives [CharZero M]
    (hv : IsTranscendenceBasis k (Sum.elim T ![a,b,c])) (hd : Directions d a b c T)
    (hp : ∀ i j, δ i (algebraMap M N (![a,b,c] j)) = if j = i then 1 else 0)
    (m : Row M) (ht : ∀ i l, δ i (algebraMap M N (T l)) = v l * algebraMap M N (m i)) :
    GradientLift d δ v := by
  intro y i
  have he (j) : δ i (algebraMap M N (Sum.elim T ![a,b,c] j)) -
      algebraMap M N (d i (Sum.elim T ![a,b,c] j)) ∈ AtRest.vanishing M v := by
    cases j with
    | inl l =>
      rw [Sum.elim_inl,hd.stationary,map_zero,sub_zero,ht]
      change AtRest v _ (0 : M)
      simpa only [zero_mul] using (AtRest.speed v l).mul (AtRest.scalar v (m i))
    | inr j =>
      simp only [Sum.elim_inr,hp,hd.normalized,apply_ite (algebraMap M N),map_one,map_zero,sub_self]
      exact Submodule.zero_mem _
  have hx : AtRest v (δ i (algebraMap M N y) - algebraMap M N (d i y)) (0 : M) :=
    derivative_difference hv (d i) (δ i) (AtRest.vanishing M v) he y
  simpa only [sub_add_cancel,zero_add] using hx.add (AtRest.scalar v (d i y))

end Septic.Diagram
