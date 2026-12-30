import Septic.CurveIndexLinearSelect
import Mathlib.SetTheory.Cardinal.Order

/-! Записка 04. §7, лемма 4. Конечный набор полиномиальных свидетельств верхней оценки размерности. -/
namespace Septic.CurveIndex
open MvPolynomial Cardinal
open scoped Classical
variable {k I : Type} [Field k] {r : ℕ} {P : Ideal (MvPolynomial I k)}

def BoundedCoordinates (r : ℕ) (P : Ideal (MvPolynomial I k)) : Prop :=
  ∀ t : Fin (r+1) → I, ∃ p : MvPolynomial (Fin (r+1)) k, p ≠ 0 ∧ rename t p ∈ P

theorem class_relation (P : Ideal (MvPolynomial I k)) {J : Type} (t : J → I)
    (p : MvPolynomial J k) :
    aeval (classTuple P ∘ t) p = 0 ↔ rename t p ∈ P := by
  rw [← aeval_rename,class_evaluate,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]

theorem bounded_coordinates [P.IsPrime] :
    BoundedCoordinates r P ↔ Algebra.trdeg k (MvPolynomial I k ⧸ P) ≤ r := by
  constructor
  · intro h
    by_contra! hn
    have hu : #(Fin (r+1)) ≤ Algebra.trdeg k (MvPolynomial I k ⧸ P) := by
      rw [mk_fin,Nat.cast_add,Nat.cast_one]
      exact (Cardinal.add_one_le_succ _).trans (Order.succ_le_of_lt hn)
    obtain ⟨t,ht⟩ := class_independent hu
    obtain ⟨p,hp,he⟩ := h t
    exact hp (algebraicIndependent_iff_injective_aeval.mp ht
      (((class_relation P t p).mpr he).trans (map_zero _).symm))
  intro h t
  by_contra! hn
  have hi : AlgebraicIndependent k (classTuple P ∘ t) := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    exact by_contra fun he => hn p he ((class_relation P t p).mp hp)
  have he := hi.cardinalMk_le_trdeg.trans h
  rw [mk_fin] at he
  exact Nat.not_succ_le_self r (by exact_mod_cast he)

end Septic.CurveIndex
