import Septic.QuadraticPreparation

/-! Записка 45, заключительный абзац. Рациональная функция
от корней нормальной септики и род слоя двойных отношений её значений. -/
namespace Septic
open IntermediateField Polynomial Module
open scoped IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x z : Label → Ω} {E : IntermediateField k Ω} {P Q : E[X]}

theorem septic_fraction_genus
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (hf : E.FG)
    (h : FractionValues P Q x z) (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (hz : crossRank k z = 2) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    K ≤ E → E ⊓ L.restrictScalars k = K →
    (OneSquare E (x 0) (z 0) →
      15 ≤ targetGenus ((stageField L E).val.restrictScalars k) z) ∧
    ∃ u : Ω, u^2 ∈ E ∧
      let D := E⟮u⟯
      let A := D.restrictScalars k
      FiniteDimensional E D ∧ finrank E D ≤ 2 ∧ Step E A ∧ A ⊓ L.restrictScalars k = K ∧
        OneSquare A (x 0) (z 0) ∧
        15 ≤ targetGenus ((stageField L A).val.restrictScalars k) z := by
  intro K L hle he
  let t := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hh : Function.Injective t := fun _ _ he => hx.inj (congrArg L.val he)
  have hc : PermutesSeven ρ t := hρ
  have hr := septic_crossRank hi hx ht
  refine ⟨fun hs => ?_,prepare_genus ρ hc hle he hh hf ht (septic_hamilton hx) hr h hp hq hz⟩
  letI := stage_galois L hle
  obtain ⟨π,hπ⟩ := stage_action ρ t hc hle he
  have hw : PermutesSeven π (stageValue L E ∘ t) := hπ
  exact square_genus hw (stage_injective E hh) (septic_hamilton hx) hr ht hf le_rfl h hz hs

end Septic
