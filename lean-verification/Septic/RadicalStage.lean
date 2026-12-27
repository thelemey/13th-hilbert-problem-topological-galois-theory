import Septic.RankRise
import Septic.Fourteen

/-! Записка 43, §§2–5. Одна подготовка даёт одновременно
рост ранга и независимость четырнадцати квадратных классов. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}

omit [CharZero k] in
theorem finite_stage_fg (M : IntermediateField E Ω) [FiniteDimensional E M] (h : E.FG) :
    (⊤ : IntermediateField k M).FG := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element E M
  have he := congrArg (fun S : IntermediateField E M => lift S) hz
  dsimp only at he
  rw [lift_adjoin,lift_top,Set.image_singleton] at he
  have hh : (M.restrictScalars k).FG := by
    rw [← he,restrictScalars_adjoin_eq_sup]
    exact fg_sup h (fg_adjoin_of_finite (Set.finite_singleton _))
  exact top_fg hh

def RadicalData {E M : Type} [Field E] [Field M] [Algebra E M]
    (k : Type) [Field k] [Algebra k M] (π : A7 ≃* (M ≃ₐ[E] M))
    (t : Label → M) (p q : E) : Prop :=
  PermutesSeven π t ∧ Function.Injective t ∧
  ∃ D : IntermediateField k M, Algebra.trdeg k D = 1 ∧
    (∀ g : A7, ∀ z ∈ D, π g z ∈ D) ∧ (∀ i, t i ∈ D) ∧
    Transcendental D (algebraMap E M p) ∧
    Transcendental D⟮algebraMap E M p⟯ (algebraMap E M q) ∧
    IndependentSquares (Sum.elim (fun i => t i - algebraMap E M p)
      (fun i => t i - algebraMap E M q))

variable [IsAlgClosed k] [IsAlgClosed Ω] [IsGalois K L]

theorem radical_stage (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x) (hf : K.FG)
    (ht : Algebra.trdeg k K = 3) (s : SolvableByTower K L) :
    ∃ B : IntermediateField k Ω, FullStage L B ∧
      ∃ (π : A7 ≃* (stageField L B ≃ₐ[B] stageField L B)) (t : Label → stageField L B)
        (p q : B), PermutesSeven π (stageValue L B ∘ x) ∧ RadicalData k π t p q := by
  obtain ⟨B,v,π,hπ,D,hd,hs,hj⟩ := (tower_iff_curve_field ρ x hρ hx hf ht).mp s
  let M := stageField L B
  letI := stage_galois L v.tower.le
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite B M
  obtain ⟨_,t,_,_,_,hi,hm,hr⟩ := centered_orbit π hπ (stage_injective B hx) D hs hj
  have he : Algebra.trdeg k M = 3 := trdeg_algebraic_three (v.tower.trdeg.trans ht)
  obtain ⟨p,q,hp,hq,hn⟩ := fourteen_classes (finite_stage_fg M (v.tower.fg hf)) hm
    (realizes_constants π hr) hi B hd he
  exact ⟨B,v,π,t,p,q,hπ,hr,hi,D,hd,hs,hm,hp,hq,hn⟩

end Septic
