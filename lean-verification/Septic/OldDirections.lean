import Septic.BadRestriction
import Septic.LineField

/-! Записка 42, §6. В отсутствие исходных плохих направлений
отношения нового направления индекса шесть не могут все лежать в E. -/
namespace Septic
open Module IntermediateField

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E M P] [IsScalarTower k E M] [IsScalarTower k E F] [IsScalarTower k F P] [IsScalarTower E F P]
    [CharZero E] [CharZero F] [IsGalois E M] [IsGalois F P]
    [FiniteDimensional E M] [FiniteDimensional E F] [FiniteDimensional F P]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    {A : IntermediateField E M} {B : IntermediateField F P}
    (ha : finrank E A = 7) (hbad : ¬HasBadDirection k A)
    (hn : ¬∀ x : M, algebraMap M (AlgebraicClosure P) x ∈ normalClosure E F (AlgebraicClosure P))
    {η : Derivation k F F}

omit [CharZero F] in
theorem old_line (hne : η ≠ 0) (he : lineField E η = ⊥) :
    ∃ (δ : Derivation k E E) (c : F), c ≠ 0 ∧ ExtendsDerivation δ (c • η) := by
  obtain ⟨b,hb⟩ := direction_nonzero (E := E) hne
  let c := (η (algebraMap E F b))⁻¹
  have hh (a : E) : (c • η) (algebraMap E F a) ∈ Set.range (algebraMap E F) := by
    rw [Derivation.smul_apply,smul_eq_mul,mul_comm]
    exact mem_bot.mp (show η (algebraMap E F a) * c ∈ (⊥ : IntermediateField E F) from by
      rw [← he]
      exact div_eq_mul_inv (η (algebraMap E F a)) (η (algebraMap E F b)) ▸
        (lineField_le _).mp le_rfl a b)
  obtain ⟨δ,hd⟩ := direction_restrict hh
  exact ⟨δ,c,inv_ne_zero hb,hd⟩

include ρ τ ha hbad hn

omit [IsScalarTower k E F] in
theorem no_old_bad {δ : Derivation k E E} (hf : ExtendsDerivation δ η) :
    ¬BadAt η B := by
  letI := FiniteDimensional.trans E F P
  letI : IsAlgClosure E (AlgebraicClosure P) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans E P _⟩
  letI : IsGalois E (AlgebraicClosure P) := ⟨⟩
  intro hs
  obtain ⟨hδ,d,hd,hi⟩ := badAt_restrict ρ τ hf ha hn hs
  exact hbad ⟨δ,d,hδ,hd,hi⟩

omit [IsScalarTower k E F] in
theorem old_index_zero {δ : Derivation k E E} (hδ : δ ≠ 0)
    (hf : ExtendsDerivation δ η) {D : Derivation k P P} (hv : ExtendsDerivation η D)
    (hb : finrank F B = 7) : directionIndex hv B = 0 := by
  rcases directionIndex_dichotomy τ hv B hb with h|h
  · exact h.1
  · exact (no_old_bad ρ τ ha hbad hn hf ⟨hf.ne_zero hδ,D,hv,h.1⟩).elim

theorem new_line (hs : BadAt η B) : lineField E η ≠ ⊥ := by
  intro he
  obtain ⟨δ,c,hc,hf⟩ := old_line hs.1 he
  exact no_old_bad ρ τ ha hbad hn hf (badAt_scale τ hs hc)

end Septic
