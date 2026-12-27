import Septic.ConstantTrace

/-! Записка 42, §§1–2. Дихотомия индекса и критерий сжатия.
Доказательство применимо к любому промежуточному полю степени семь. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField

theorem degree_intersection_bot {C E M : Type} [Field C] [Field E] [Field M]
    [Algebra C M] [Algebra E M] [Algebra C E] [IsScalarTower C E M]
    (D : IntermediateField C M) (A : IntermediateField E M) (h : D = ⊥) :
    finrank C (intersection D A) = 1 := by
  subst D
  have he := finrank_mul_finrank C (intersection (⊥ : IntermediateField C M) A)
    (⊥ : IntermediateField C M)
  rw [IntermediateField.finrank_bot] at he
  exact Nat.eq_one_of_mul_eq_one_right he

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsGalois E M] [FiniteDimensional E M]
    [CharZero E] (ρ : A7 ≃* (M ≃ₐ[E] M))
    {δ : Derivation k E E} {d : Derivation k M M}
    (hd : ExtendsDerivation δ d) (A : IntermediateField E M)

include ρ in
theorem directionIndex_zero (hn : ¬NewConstant E d) :
    directionIndex hd A = 0 := by
  obtain ⟨hf,_,_⟩ := constants_galois ρ hd
  have he := (directionIndex_succ hd A).trans (degree_intersection_bot _ A (hd.no_new hn))
  exact Nat.add_left_cancel (he.trans (Nat.add_zero 1).symm)

include ρ in
theorem directionIndex_full (hn : NewConstant E d) :
    1 + directionIndex hd A = finrank E A := by
  obtain ⟨hf,hg,_⟩ := constants_galois ρ hd
  obtain ⟨_,_,τ,hτ⟩ := constants_full ρ hd hn
  exact (directionIndex_succ hd A).trans (degree_intersection _ A τ hτ)

include ρ in
theorem directionIndex_dichotomy (ha : finrank E A = 7) :
    (directionIndex hd A = 0 ∧ hd.field = ⊥) ∨
    (directionIndex hd A = 6 ∧ IsGalois (constants δ) hd.field ∧
      finrank (constants δ) hd.field = 2520 ∧ adjoin E (hd.field : Set M) = ⊤ ∧
      Nonempty (A7 ≃* (hd.field ≃ₐ[constants δ] hd.field))) := by
  by_cases hn : NewConstant E d
  · obtain ⟨ht,hf,τ,_⟩ := constants_full ρ hd hn
    have he := (directionIndex_full ρ hd A hn).trans ha
    exact Or.inr ⟨by omega,(constants_galois ρ hd).2.1,hf,ht,⟨ρ.trans τ⟩⟩
  · exact Or.inl ⟨directionIndex_zero ρ hd A hn,hd.no_new hn⟩

include ρ in
theorem directionIndex_six_iff (ha : finrank E A = 7) :
    directionIndex hd A = 6 ↔ NewConstant E d := by
  constructor
  · intro h
    by_contra hn
    rw [directionIndex_zero ρ hd A hn] at h
    contradiction
  · intro hn
    have he := (directionIndex_full ρ hd A hn).trans ha
    omega

variable (k) in
def HasBadDirection (A : IntermediateField E M) : Prop :=
  ∃ (δ : Derivation k E E) (d : Derivation k M M) (_ : δ ≠ 0)
    (hd : ExtendsDerivation δ d), directionIndex hd A = 6

variable [CharZero M] [IsScalarTower k E M]

theorem compression_iff_bad_direction (ht : Algebra.trdeg k E = 3) (ha : finrank E A = 7) :
    HasCompression k ρ ↔ HasBadDirection k A := by
  rw [compression_iff_first_integral ρ ht]
  constructor
  · rintro ⟨δ,d,hδ,hd,hn⟩
    exact ⟨δ,d,hδ,hd,(directionIndex_six_iff ρ hd A ha).mpr hn⟩
  · rintro ⟨δ,d,hδ,hd,hs⟩
    exact ⟨δ,d,hδ,hd,(directionIndex_six_iff ρ hd A ha).mp hs⟩

end Septic
