import Septic.MotionsSubstitutionCuts

/-! Записка 61. §6. Число подстановок равно степени поля коэффициентов любой из них над полем матрицы. -/
namespace Septic.Motions
open Finset Polynomial
open scoped Classical
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
variable {x : Fin n → L} {v : Fin (d+1) → M} {z : Fin d → M}

open IntermediateField Module

theorem QuotientModel.substitution_count [Infinite k] [IsAlgClosed M] [CharZero M]
    (h : QuotientModel G i e T B) (hx : Function.Injective x) (hd : d+1 < n)
    (hi : AlgebraicIndependent L A) {P : M[X]} (hp : P ∈ cutPolynomials x A) :
    Nat.card (cutPolynomials x A) =
      finrank (cutBase L A) (adjoin (cutBase L A) (Set.range P.coeff)) := by
  let U := powerPlane d x
  have hf : BaseFree M (planeForms U T) := h.plane_free (powerPlane_independent hx hd)
  have he : {z : Fin d → M | PlaneCut U A (Fin.cons 1 z)} =
      cutSolutions (chartForms (planeForms U T) 1) A := by
    ext z
    exact (planeCut_iff _).trans (normalized_cuts hf).symm
  rw [cutPolynomials_eq,show powerPlane d x = U from rfl,he] at hp ⊢
  obtain ⟨z,⟨hc,p,hp⟩,rfl⟩ := hp
  rw [Nat.card_image_of_injective planePoly_injective _,planePoly_field]
  exact hc.count hp hi

end Septic.Motions
