import Septic.SharpPair
import Septic.SharpOrientation
import Septic.StageDegree

/-! Записка 41, предложение 8. Необходимость кратности трём
и достижение границы за один шаг при сохранении группы. -/
namespace Septic.Sharp
open IntermediateField Module

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    [CharZero Ω] [IsAlgClosed Ω] {a b c : Ω} {x : Label → Ω}
    (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3)

include h hx ht in
theorem degree_divisible (i : Label) {B : IntermediateField (orientedBase k a b c x) Ω}
    (hi : B.restrictScalars k ⊓ (septicField k a b c x).restrictScalars k =
      orientedBase k a b c x)
    {z : Ω} (h₁ : RationalImage B (x i) z) (h₂ : RationalImage B (exampleValue (x i)) z) :
    3 ∣ finrank (orientedBase k a b c x) B :=
  oriented_dvd h hx i (septic_stage_degree h hx ht hi i) h₁ h₂

include h hx ht in
theorem degree_attained (i : Label) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ B : IntermediateField K Ω, FullStage L (B.restrictScalars k) ∧
      Step K (B.restrictScalars k) ∧ FiniteDimensional K B ∧ finrank K B = 3 ∧
      ∃ z : Ω, z ∉ (⊥ : IntermediateField B Ω) ∧ RationalImage B (x i) z ∧
        RationalImage B (exampleValue (x i)) z := by
  intro K L
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group h hx ht
  let u := labelIn K x
  have hu : Function.Injective u := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨B,hf,hs,hb,hl,z,hz,h₁,h₂⟩ := pair_step ρ u hρ hu i
  have hd : 3 ∣ finrank K B := degree_divisible h hx ht i hf.inter h₁ h₂
  exact ⟨B,hf,hs,hb,le_antisymm hl (Nat.le_of_dvd (finrank_pos (R := K) (M := B)) hd),
    z,hz,h₁,h₂⟩

end Septic.Sharp
