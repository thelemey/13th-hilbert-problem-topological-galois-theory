import Septic.BadAt

/-! Записка 42, следствие 3, формула (4).
Равенство множеств направлений записано на ненулевых представителях. -/
namespace Septic
open Module IntermediateField

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower k E M] [IsScalarTower k E F] [IsScalarTower k E P]
    [IsScalarTower k M P] [IsScalarTower k F P] [IsScalarTower E M P] [IsScalarTower E F P]
    [CharZero E] [CharZero M] [CharZero F]
    [IsGalois E M] [IsGalois E F] [IsGalois F P]
    [FiniteDimensional E M] [FiniteDimensional E F] [FiniteDimensional F P]
    {δ : Derivation k E E} {η : Derivation k F F}
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    {A : IntermediateField E M} {B : IntermediateField F P}
    (hi : MeetInBase E M F P) (ha : finrank E A = 7) (hb : finrank F B = 7)

include ρ τ hi ha hb

omit [IsScalarTower k E F] in
theorem badAt_normal (hf : ExtendsDerivation δ η) : BadAt η B ↔ BadAt δ A := by
  obtain ⟨d,hm,_⟩ := unique_extension (M := M) δ
  obtain ⟨D,hv,_⟩ := unique_extension (M := P) η
  have he := index_eq_normal ρ τ hm hf (compatible_square hm hf hv) hv hi ha hb
  rw [badAt_iff hv B,badAt_iff hm A,he]
  refine and_congr ⟨fun hn => ?_,hf.ne_zero⟩ Iff.rfl
  obtain ⟨a,hs⟩ := direction_nonzero (E := E) hn
  intro h
  apply hs
  rw [hf a,h,Derivation.zero_apply,map_zero]

theorem invariant_bad_iff (η : Derivation k F F) :
    (BadAt η B ∧ InvariantLine E η) ↔
      ∃ (δ : Derivation k E E) (a : F), a ≠ 0 ∧ BadAt δ A ∧ ExtendsDerivation δ (a • η) := by
  rw [invariant_line_iff]
  constructor
  · rintro ⟨hb',_,a,he,δ,hf⟩
    exact ⟨δ,a,he,(badAt_normal ρ τ hi ha hb hf).mp (badAt_scale τ hb' he),hf⟩
  · rintro ⟨δ,a,he,hd,hf⟩
    have hh := (badAt_scale_iff τ B he).mp ((badAt_normal ρ τ hi ha hb hf).mpr hd)
    exact ⟨hh,hh.1,a,he,δ,hf⟩

end Septic
