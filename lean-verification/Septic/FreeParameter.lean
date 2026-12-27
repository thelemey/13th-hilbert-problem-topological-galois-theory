import Septic.AlgebraicTransport
import Septic.SecantSlope

/-! Записка 44, §9. Обмен двух независимых переменных и добавление
новой координаты к независимому набору. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {a b : Ω}

theorem free_cons {n : ℕ} {y : Fin n → Ω} (hy : AlgebraicIndependent F y)
    {D : IntermediateField F Ω} (hd : ∀ i, y i ∈ D) (ha : Transcendental D a) :
    AlgebraicIndependent F (Matrix.vecCons a y) := by
  have hl : Algebra.adjoin F (Set.range y) ≤ D.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hd i
  have hi := (hy.option_iff_transcendental a).mpr
    (fun he => ha (IsAlgebraic.tower_top_of_subalgebra_le hl he))
  have he : Matrix.vecCons a y = (fun o : Option (Fin n) => o.elim a y) ∘ (finSuccEquiv n) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [he]
  exact hi.comp _ (finSuccEquiv n).injective

theorem independent_pair_iff :
    AlgebraicIndependent F ![a,b] ↔ Transcendental F b ∧ Transcendental F⟮b⟯ a := by
  constructor
  · intro hi
    refine ⟨hi.transcendental 1,IntermediateField.transcendental_adjoin_iff.mpr ?_⟩
    have hh := hi.transcendental_adjoin (s := {1}) (i := 0) (by simp)
    rw [Set.image_singleton] at hh
    exact hh
  · rintro ⟨hb,ha⟩
    exact free_cons (algebraicIndependent_iff_transcendental.mpr hb)
      (fun i => by fin_cases i; exact mem_adjoin_simple_self F b) ha

theorem exchange_transcendental (ha : Transcendental F a) (hb : Transcendental F⟮a⟯ b) :
    Transcendental F⟮b⟯ a := by
  have hi := independent_pair_iff.mpr ⟨ha,hb⟩
  apply IntermediateField.transcendental_adjoin_iff.mpr
  have hh := hi.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  rw [Set.image_singleton] at hh
  exact hh

theorem transcendental_over {E : Type} [Field E] [Algebra E Ω]
    (ha : Transcendental E a) (h : ∀ x : F, IsAlgebraic E (algebraMap F Ω x)) :
    Transcendental F a :=
  fun he => ha (transport_algebraic (RingHom.id Ω) h he)

theorem transcendental_over_adjoin {E : Type} [Field E] [Algebra E Ω] {s : Set Ω}
    (ha : Transcendental E a) (h : ∀ x : F, IsAlgebraic E (algebraMap F Ω x))
    (hs : ∀ x ∈ s, IsAlgebraic E x) : Transcendental (adjoin F s) a :=
  fun he => ha (algebraic_adjoin_of h hs he)

end Septic
