import Septic.CommonOrbit
import Septic.TwoFractions
import Septic.TwoArrows
import Septic.RankTransport

/-! Записка 44, §7. Совместное продолжение двух дробей с общей
метки после одного допустимого шага степени не выше трёх. -/
namespace Septic
open Polynomial IntermediateField Module
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω} [IsGalois K L]

def AtMostCubic (E F : IntermediateField k Ω) : Prop :=
  ∃ B : IntermediateField E Ω, F = B.restrictScalars k ∧ FiniteDimensional E B ∧ finrank E B ≤ 3

theorem cubic_witness (s : FullStage L E)
    {π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)}
    {x t : Label → stageField L E}
    (hπ : PermutesSeven π x) (hx : Function.Injective x)
    (ht : PermutesSeven π t) (hi : Function.Injective t) :
    ∃ F : IntermediateField k Ω, FullStage L F ∧ Step E F ∧ AtMostCubic E F ∧
      ∃ z, z ∉ (⊥ : IntermediateField F Ω) ∧ RationalImage F (x 0 : Ω) z ∧
        RationalImage F (t 0 : Ω) z := by
  letI := stage_galois L s.tower.le
  obtain ⟨A,hd,u,v,hu,hv,hn,hm⟩ := same_field hπ hx ht hi
  letI : FiniteDimensional E A := finite_of_finrank_pos (by omega)
  obtain ⟨B,hF,hs,hb,hl,z,hz,h₁,h₂⟩ := two_arrows s π hd hn hm
  rw [hu] at h₁
  rw [hv] at h₂
  exact ⟨B.restrictScalars k,hF,hs,⟨B,rfl,hb,hl⟩,z,hz,h₁,h₂⟩

theorem common_arrows (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x) (s : FullStage L E)
    {π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)}
    (hπ : PermutesSeven π (stageValue L E ∘ x))
    {t : Label → stageField L E} (ht : PermutesSeven π t) (hi : Function.Injective t) :
    ∃ F : IntermediateField k Ω, FullStage L F ∧ Step E F ∧ AtMostCubic E F ∧
      ∃ (z : Label → Ω) (P Q R S : F[X]), Function.Injective z ∧
        FractionValues P Q (L.val ∘ x) z ∧ FractionValues R S ((stageField L E).val ∘ t) z ∧
        P.natDegree ≤ 2 ∧ Q.natDegree ≤ 2 ∧ R.natDegree ≤ 2 ∧ S.natDegree ≤ 2 := by
  letI := stage_galois L s.tower.le
  obtain ⟨F,hF,hs,hl,z,hz,h₁,h₂⟩ := cubic_witness s hπ (stage_injective E hx) ht hi
  letI := stage_galois L hF.tower.le
  obtain ⟨τ,hτ⟩ := stage_action ρ x hρ hF.tower.le hF.inter
  obtain ⟨w,hw,hj,hw',_⟩ := transfer_orbit hπ hx hs.le (τ := τ) hτ ht hi
  have hw₀ : RationalImage F (w 0 : Ω) z := (hw' 0).symm ▸ h₂
  have hh : (stageField L F).val ∘ w = (stageField L E).val ∘ t := by funext i; exact hw' i
  have hj' : (stageField L F).val ∘ (stageValue L F ∘ x) = L.val ∘ x := by funext i; rfl
  have hx₀ : (stageValue L F (x 0) : Ω) = (stageValue L E (x 0) : Ω) := rfl
  have h₁' : RationalImage F (stageValue L F (x 0) : Ω) z := by rw [hx₀]; exact h₁
  have hg := two_fractions (F := F) (D := stageField L F) (π := τ)
    (x := stageValue L F ∘ x) (t := w) (z := z) hτ (stage_injective F hx) hw hj hz h₁' hw₀
  refine ⟨F,hF,hs,hl,?_⟩
  rw [hh,hj'] at hg
  exact hg

end Septic
