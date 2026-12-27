import Septic.CurveConstants
import Septic.DiagonalJump

/-! Записка 42, теорема 5. Каждая непостоянная функция на поле
кривой с точным действием избегает всех старых полей двух параметров. -/
namespace Septic
open Module IntermediateField

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower k E M] [IsScalarTower k E F] [IsScalarTower k F P]
    [IsScalarTower k E P] [IsScalarTower E M P] [IsScalarTower E F P]
    [CharZero k] [IsAlgClosed k] [CharZero E] [CharZero F]
    [IsGalois E M] [IsGalois F P] [FiniteDimensional E M] [FiniteDimensional E F]
    [FiniteDimensional F P] [Algebra.IsAlgebraic E P]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    {A : IntermediateField E M} (ha : finrank E A = 7) (hbad : ¬HasBadDirection k A)
    (hn : ¬∀ x : M, algebraMap M (AlgebraicClosure P) x ∈ normalClosure E F (AlgebraicClosure P))
    (D : IntermediateField k P) (ht : Algebra.trdeg k D = 1)
    (hf : ∀ g : A7, (∀ z ∈ D, τ g z = z) → g = 1)
    {u : P} (hu : u ∈ D) (hne : u ∉ (⊥ : IntermediateField k P))

include ρ ha hbad hn ht hf hu hne

theorem curve_evaluation_injective : Function.Injective (derivativeEval k E u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro δ hz
  by_contra he
  letI : IsAlgClosure E (AlgebraicClosure P) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans E P _⟩
  letI : IsGalois E (AlgebraicClosure P) := ⟨⟩
  obtain ⟨d,hm,_⟩ := unique_extension (M := M) δ
  obtain ⟨η,hδ,_⟩ := unique_extension (M := F) δ
  obtain ⟨v,hv,_⟩ := unique_extension (M := P) η
  have hh : v = prolong P δ := (unique_extension (M := P) δ).unique
    (hδ.trans hv) (prolong_spec δ)
  have hc := curve_new_constant τ D ht hf hu hne v (hh.symm ▸ (show prolong P δ u = 0 from hz))
  have hz' : directionIndex hm A = 0 := by
    rcases directionIndex_dichotomy ρ hm A ha with h | h
    · exact h.1
    · exact (hbad ⟨δ,d,he,hm,h.1⟩).elim
  obtain ⟨B,hb⟩ := exists_degree_seven τ
  have hs := (directionIndex_six_iff τ hv B hb).mpr hc
  exact hn (jump_normal ρ τ hm hδ hv ha hz' hs)

theorem curve_obstruction [CharZero P] (he : Algebra.trdeg k E = 3) :
    Function.Injective (derivativeEval k E u) ∧
    (∀ t h : E, AlgebraicIndependent k ![t,h] →
      wedge k ![u,algebraMap E P t,algebraMap E P h] ≠ 0) ∧
    (∀ S : IntermediateField k E, Algebra.trdeg k S < 3 → Transcendental S u) := by
  have hi := curve_evaluation_injective ρ τ ha hbad hn D ht hf hu hne
  exact ⟨hi,fun _ _ => independent_pair_wedge hi he,
    fun S hs => avoids_small_field hi S (hs.trans_eq he.symm)⟩

end Septic
