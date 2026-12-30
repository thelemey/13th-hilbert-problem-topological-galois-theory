import Septic.MotionsFreeMotion
import Septic.MotionsOrbitRatios
import Septic.MotionsQuotientCuts
import Septic.MotionsSubstitutionField

/-! Записка 61. §6. Действие, переставляющее корни и фиксирующее подстановку, сохраняет все координаты фактора. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}

omit [Algebra k L] [IsScalarTower k L M] in
theorem power_permuted {σ : M ≃ₐ[k] M} {g : Equiv.Perm (Fin n)}
    (hx : ∀ l, σ (algebraMap L M (x l)) = algebraMap L M (x (g l)))
    (hz : ∀ j, σ (z j) = z j) :
    σ ∘ combination (powerPlane d x) (Fin.cons 1 z) =
      combination (powerPlane d x) (Fin.cons 1 z) ∘ g := by
  funext l
  simp only [Function.comp_apply,combination,Algebra.smul_def,powerPlane,
    map_sum,map_mul,map_pow,hx]
  apply sum_congr rfl
  intro j _
  cases j using Fin.cases <;> simp [hz]

theorem QuotientModel.invariant_motion (h : QuotientModel G i e T B)
    {σ : M ≃ₐ[k] M} {g : G}
    (hx : ∀ l, σ (algebraMap L M (x l)) = algebraMap L M (x (g.val l)))
    (hz : ∀ j, σ (z j) = z j) (p : T) :
    σ (MvPolynomial.aeval z (chartForms (planeForms (powerPlane d x) T) 1 p)) =
      MvPolynomial.aeval z (chartForms (planeForms (powerPlane d x) T) 1 p) := by
  simp only [chartForms_eval,map_one,planeForms_eval]
  exact (orbit_natural σ.toAlgHom _ p).trans (by
    rw [show σ.toAlgHom ∘ combination (powerPlane d x) (Fin.cons 1 z) = _ from
      power_permuted hx hz]
    exact h.system.invariant _ g p)

end Septic.Motions
