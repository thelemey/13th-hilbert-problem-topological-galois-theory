import Septic.NormalGeneration
import Septic.JumpDegree

/-! Записка 42, теорема 2. Нормальное замыкание при скачке индекса.
Ω можно взять равным алгебраическому замыканию P. -/
namespace Septic
open Module IntermediateField

variable {k E M F P Ω : Type} [Field k] [Field E] [Field M] [Field F] [Field P] [Field Ω]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E M P] [IsScalarTower E F P] [CharZero E]
    {δ : Derivation k E E} {d : Derivation k M M} {η : Derivation k F F}
    {D : Derivation k P P}

theorem ExtendsDerivation.regular_of_noNew (hm : ExtendsDerivation δ d)
    (hn : ¬NewConstant E d) : algebraicClosure (constants δ) M = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  rw [← hm.no_new hn,hm.mem_field]
  apply kills_algebraic d _ (mem_algebraicClosure_iff.mp hz)
  intro a
  exact (hm.mem_field _).mp (hm.field.algebraMap_mem a)

variable [Algebra E Ω] [Algebra P Ω] [Algebra M Ω] [IsScalarTower E M Ω]
    [IsScalarTower M P Ω] [IsScalarTower E P Ω] [IsGalois E Ω]
    [IsGalois E M] [IsGalois F P] [FiniteDimensional E M]
    [FiniteDimensional E F] [FiniteDimensional F P] [CharZero F]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    (hm : ExtendsDerivation δ d) (hf : ExtendsDerivation δ η)
    (hv : ExtendsDerivation η D) {A : IntermediateField E M} {B : IntermediateField F P}

omit [IsScalarTower E M P] in
include ρ τ hf in
theorem jump_normal (ha : finrank E A = 7) (hz : directionIndex hm A = 0)
    (hs : directionIndex hv B = 6) : ∀ x : M, algebraMap M Ω x ∈ normalClosure E F Ω := by
  have hn : ¬NewConstant E d := by
    intro hn
    have := (directionIndex_six_iff ρ hm A ha).mpr hn
    omega
  have hn' : NewConstant F D := by
    by_contra he
    have := directionIndex_zero τ hv B he
    omega
  letI := FiniteDimensional.trans E F P
  apply normal_contains ρ (hm.regular_of_noNew hn) (hv.field : Set P) _
    (constants_full τ hv hn').1
  intro z hz
  exact (hf.trans hv).algebraic_constant (IsIntegral.of_finite E z) hz

include ρ τ hf in
theorem jump_obstruction [CharZero M] (hu : ExtendsDerivation d D)
    (ha : finrank E A = 7) (hz : directionIndex hm A = 0)
    (hs : directionIndex hv B = 6) :
    (2520 * finrank (constants δ) hf.field ∣ finrank E F) ∧
    ∀ x : M, algebraMap M Ω x ∈ normalClosure E F Ω :=
  ⟨(jump_degree ρ τ hm hf hu hv ha hz hs).2,jump_normal ρ τ hm hf hv ha hz hs⟩

end Septic
