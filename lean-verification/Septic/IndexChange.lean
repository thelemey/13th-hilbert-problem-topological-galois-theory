import Septic.JumpNormal

/-! Записка 42, §§2–5. Сохранение ненулевого индекса и критерии
неизменности индекса продолженного дифференцирования. -/
namespace Septic
open Module IntermediateField

variable {k E M F P Ω : Type} [Field k] [Field E] [Field M] [Field F] [Field P] [Field Ω]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    {δ : Derivation k E E} {d : Derivation k M M} {η : Derivation k F F}
    {D : Derivation k P P}

def MeetInBase (E M F P : Type) [Field E] [Field M] [Field F] [Field P]
    [Algebra E M] [Algebra M P] [Algebra F P] : Prop :=
  ∀ x : M, algebraMap M P x ∈ Set.range (algebraMap F P) → x ∈ Set.range (algebraMap E M)

omit [Algebra k E] [Algebra k F] [Algebra E F] [Algebra E P] in
theorem new_persists (hi : MeetInBase E M F P) (hu : ExtendsDerivation d D)
    (hn : NewConstant E d) : NewConstant F D := by
  obtain ⟨z,hz,he⟩ := hn
  refine ⟨algebraMap M P z,fun h => hz (mem_bot.mpr (hi z (mem_bot.mp h))),?_⟩
  rw [hu _,he,map_zero]

variable [CharZero E] [CharZero F] [IsGalois E M] [IsGalois F P]
    [FiniteDimensional E M] [FiniteDimensional F P]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    (hm : ExtendsDerivation δ d) (hf : ExtendsDerivation δ η)
    (hu : ExtendsDerivation d D) (hv : ExtendsDerivation η D)
    {A : IntermediateField E M} {B : IntermediateField F P}

omit [Algebra E F] [Algebra E P] in
include ρ τ hu in
theorem index_change (hi : MeetInBase E M F P)
    (ha : finrank E A = 7) (hb : finrank F B = 7) :
    directionIndex hv B = directionIndex hm A ∨
      (directionIndex hm A = 0 ∧ directionIndex hv B = 6) := by
  by_cases hn : NewConstant E d
  · exact Or.inl (((directionIndex_six_iff τ hv B hb).mpr (new_persists hi hu hn)).trans
      ((directionIndex_six_iff ρ hm A ha).mpr hn).symm)
  rw [directionIndex_zero ρ hm A hn]
  rcases directionIndex_dichotomy τ hv B hb with hh|hh
  · exact Or.inl hh.1
  · exact Or.inr ⟨rfl,hh.1⟩

variable [IsScalarTower E M P] [IsScalarTower E F P] [FiniteDimensional E F]

include ρ τ hf hu in
theorem index_eq_of_degree [CharZero M] (hi : MeetInBase E M F P)
    (ha : finrank E A = 7) (hb : finrank F B = 7)
    (hdeg : ¬2520 * finrank (constants δ) hf.field ∣ finrank E F) :
    directionIndex hv B = directionIndex hm A := by
  rcases index_change ρ τ hm hu hv hi ha hb with h | ⟨hz,hs⟩
  · exact h
  · exact (hdeg (jump_degree ρ τ hm hf hu hv ha hz hs).2).elim

variable [Algebra E Ω] [Algebra M Ω] [Algebra P Ω] [IsScalarTower E P Ω]
    [IsScalarTower E M Ω] [IsScalarTower M P Ω] [IsGalois E Ω]

omit [IsScalarTower E M P] in
include ρ τ hf hu in
theorem index_eq_of_normal_closure (hi : MeetInBase E M F P)
    (ha : finrank E A = 7) (hb : finrank F B = 7)
    (hn : ¬∀ x : M, algebraMap M Ω x ∈ normalClosure E F Ω) :
    directionIndex hv B = directionIndex hm A := by
  rcases index_change ρ τ hm hu hv hi ha hb with h | ⟨hz,hs⟩
  · exact h
  · exact (hn (jump_normal ρ τ hm hf hv ha hz hs)).elim

end Septic
