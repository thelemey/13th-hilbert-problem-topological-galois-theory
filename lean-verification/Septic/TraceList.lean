import Septic.CandidateTest
import Septic.SevenTrace
import Septic.SplitSpan

/-! Записка 51. От следового нуля над любым промежуточным полем к одному списку на кривой. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}

inductive TraceValues {T : Type} [Field T] : (Label → T) → Prop
  | of_trace {E A L : Type} [Field E] [Field A] [Field L] [CharZero A]
      [Algebra E A] [Algebra E L] (j : L →+* T)
      (σ : Label ↪ (A →ₐ[E] L)) (hd : finrank E A = 7)
      {z h : A} (hz : z ≠ 0) (hh : h ≠ 0)
      (hI : 7*(h^2/z)-algebraMap E A (Algebra.trace E A (h^2/z)) = 0) :
      TraceValues (j ∘ slots σ z)

theorem TraceValues.square {Z : Label → M} (h : TraceValues Z) : SquareRatios Z := by
  cases h with
  | @of_trace E A L _ _ _ _ _ _ j σ hd z h hz hh hI =>
    obtain ⟨a,ha⟩ := (seven_trace_iff hd (h^2/z)).mpr hI
    have hn : a ≠ 0 := by
      intro he
      exact div_ne_zero (pow_ne_zero 2 hh) hz (by rw [← ha,he,map_zero])
    have hu := (map_ne_zero_iff _ (algebraMap E L).injective).mpr hn
    apply common_square (T:=j ∘ slots σ h) ((map_ne_zero_iff j j.injective).mpr hu)
    intro l
    simp only [Function.comp_apply,slots,← map_pow,← map_mul,← (σ l).commutes,ha,
      div_mul_cancel₀ _ hz]

def TraceCandidate (k : Type) [Field k] [Algebra k F] (X : Label → M) (B : Frame F) (D : F) :=
  Transcendental k D ∧ ∃ Y Z, B.On X Y ∧
    (∀ i, (1-algebraMap F M D*Y i^2)*Z i = 1-Y i^2) ∧ TraceValues Z

theorem TraceCandidate.ratios {D : F} (h : TraceCandidate k X B D) :
    Estimates.AdmissibleRatio k X B D := by
  obtain ⟨hd,Y,Z,he,hz,ht⟩ := h
  exact ⟨hd,Y,Z,he,hz,ht.square⟩

def traceData (k : Type) [Field k] (X : Label → M) (F : Type)
    [Field F] [Algebra F M] [Algebra k F] : Set (FullData F) :=
  {z | ∃ (B : Frame F) (D : F), TraceCandidate k X B D ∧ z = (projectiveData (entries B),D)}

theorem trace_subset (k : Type) [Field k] [Algebra k F] (X : Label → M) :
    traceData k X F ⊆ Estimates.feasible k X F := by
  rintro _ ⟨B,D,ht,rfl⟩
  exact ⟨B,D,ht.ratios,rfl⟩

end Septic.Parameters
