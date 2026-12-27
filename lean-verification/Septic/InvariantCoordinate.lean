import Septic.UnorderedField
import Septic.CurveConstants
import Septic.RankOne

/-! Записка 47. Выбор неподвижного параметра u на кривой
и дифференцирования по нему без изменения поля. -/
namespace Septic
open Polynomial Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {w v : Label → M}
open IntermediateField

theorem label_not_constant (r : Realizes k w) (hi : Function.Injective w) (i : Label) :
    w i ∉ (⊥ : IntermediateField k M) := by
  intro he
  obtain ⟨a,ha⟩ := mem_bot.mp he
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨g,hg⟩ := moveLabel i j
  obtain ⟨σ,hσ⟩ := r g
  have hh := σ.commutes a
  rw [ha,hσ,hg] at hh
  exact hj (hi hh)

theorem transcendental_coefficient [IsAlgClosed k]
    (r : Realizes k w) (hi : Function.Injective w) :
    ∃ n : ℕ, Transcendental k ((pointsPolynomial univ w).coeff n) := by
  by_contra! h
  have he : unorderedField k w = ⊥ := by
    apply eq_bot_iff.mpr
    apply adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    have hh := mem_algebraicClosure_iff.mpr (not_not.mp (h n))
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hh
    exact hh
  letI : Algebra.IsAlgebraic k (unorderedField k w) := by rw [he];infer_instance
  have ha := (unordered_algebraic k w 0).isIntegral.trans_isAlgebraic k
  have hh := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hh
  exact label_not_constant r hi 0 hh

variable [CharZero M] [IsAlgClosed k]

theorem invariant_coordinate {E : Type} [Field E] [Algebra E M] [Algebra k E]
    [IsScalarTower k E M] (π : A7 ≃* (M ≃ₐ[E] M))
    (hw : PermutesSeven π w) (hi : Function.Injective w)
    (D : IntermediateField k M) (hm : ∀ i, w i ∈ D) :
    ∃ u ∈ D, Transcendental k u ∧ (∀ g, π g u = u) ∧ ∃ d : Derivation k M M, d u = 1 := by
  obtain ⟨n,hn⟩ := transcendental_coefficient (realizes_constants (k := k) π hw) hi
  refine ⟨_,points_coeff_mem hm n,hn,fun g =>
    points_invariant (π g).toRingEquiv.toRingHom g.val (hw g) n,?_⟩
  obtain ⟨d,hd⟩ := coordinates_of_independent (algebraicIndependent_iff_transcendental.mpr hn)
  exact ⟨d 0,(hd 0 0).trans (if_pos rfl)⟩

end Septic
