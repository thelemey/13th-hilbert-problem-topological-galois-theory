import Septic.CurveJoinRank

/-! Записка 51. Ранг поля коэффициентов и независимость каждой непостоянной функции восстановленной кривой. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}

open scoped IntermediateField

theorem curve_has_parameter (hd : Algebra.trdeg k D = 1) :
    ∃ a ∈ D, Transcendental k a := by
  by_contra! hn
  letI : Algebra.IsAlgebraic k D := ⟨fun z =>
    IntermediateField.isAlgebraic_iff.mpr (not_not.mp (hn z.val z.property))⟩
  exact zero_ne_one ((trdeg_eq_zero (R:=k) (A:=D)).symm.trans hd)

theorem simple_three {F : Type} [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M]
    (he : Algebra.trdeg k F⟮a⟯ = 3) :
    (Algebra.trdeg k F = 2 ∧ Transcendental F a) ∨ Algebra.trdeg k F = 3 := by
  letI : FaithfulSMul F F⟮a⟯ :=
    (faithfulSMul_iff_algebraMap_injective F F⟮a⟯).mpr (algebraMap F F⟮a⟯).injective
  rw [← trdeg_add_eq k F] at he
  by_cases hn : IsAlgebraic F a
  · right
    letI : Module.Finite F F⟮a⟯ := adjoin.finiteDimensional hn.isIntegral
    rwa [trdeg_eq_zero (R:=F),add_zero] at he
  refine Or.inl ⟨?_,hn⟩
  rw [trdeg_singleton hn] at he
  apply (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.one_lt_aleph0).mp
  rw [he]
  norm_num

theorem joined_parameter {P : IntermediateField k M}
    (hd : Algebra.trdeg k D = 1) (ha : a ∈ D) (ht : Transcendental k a)
    (hj : Algebra.trdeg k (↥(P ⊔ D)) = 3) :
    (Algebra.trdeg k P = 2 ∧ Transcendental P a) ∨ Algebra.trdeg k P = 3 := by
  exact simple_three (a:=a) (F:=P) (curve_join_rank hd ha ht hj)

theorem two_or_three {P : IntermediateField k M}
    (hd : Algebra.trdeg k D = 1) (hj : Algebra.trdeg k (↥(P ⊔ D)) = 3) :
    2 ≤ Algebra.trdeg k P ∧
      (Algebra.trdeg k P = 2 → ∀ a ∈ D, Transcendental k a → Transcendental P a) := by
  refine ⟨?_,fun hp a ha ht => ?_⟩
  · obtain ⟨a,ha,ht⟩ := curve_has_parameter hd
    rcases joined_parameter hd ha ht hj with ⟨hh,_⟩|hh
    · exact hh.ge
    rw [hh]
    norm_num
  rcases joined_parameter hd ha ht hj with ⟨_,hh⟩|hh
  · exact hh
  rw [hp] at hh
  norm_num at hh

end Septic.Parameters
