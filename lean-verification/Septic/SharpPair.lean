import Septic.SharpRows
import Septic.TwoArrows

/-! Записка 41, §12. Обе координаты примера порождают
расширение степени семь. К ним применима лемма о двух стрелках. -/
namespace Septic.Sharp
open Polynomial Module IntermediateField
open scoped IntermediateField

variable {E M : Type} [Field E] [Field M] [Algebra E M] {x : M}

theorem outside (hd : (minpoly E x).natDegree = 7) :
    x ∉ (⊥ : IntermediateField E M) ∧ exampleValue x ∉ (⊥ : IntermediateField E M) := by
  have hn : exampleValue x ∉ (⊥ : IntermediateField E M) := by
    intro he
    obtain ⟨d,h⟩ := mem_bot.mp he
    let P : E[X] := X^4 + X^3 + 1 - C d
    have hp : P.natDegree = 4 := by unfold P; compute_degree!
    have hnz : P ≠ 0 := by intro hz; simp [hz] at hp
    have ha : aeval x P = 0 := by simp [P,h,exampleValue]
    have hl := natDegree_le_of_dvd (minpoly.dvd E x ha) hnz
    omega
  refine ⟨fun h => hn ?_,hn⟩
  exact add_mem (add_mem (pow_mem h _) (pow_mem h _)) (one_mem _)

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω} [IsGalois K L]

theorem pair_step (ρ : A7 ≃* (L ≃ₐ[K] L)) (u : Label → L)
    (hρ : ∀ g i, ρ g (u i) = u (g • i)) (hu : Function.Injective u) (i : Label) :
    ∃ B : IntermediateField K Ω, FullStage L (B.restrictScalars k) ∧
      Step K (B.restrictScalars k) ∧ FiniteDimensional K B ∧ finrank K B ≤ 3 ∧
      ∃ z : Ω, z ∉ (⊥ : IntermediateField B Ω) ∧ RationalImage B (u i : Ω) z ∧
        RationalImage B (exampleValue (u i : Ω)) z := by
  have h : FullStage L K := ⟨.refl,inf_eq_left.mpr (base_le L)⟩
  obtain ⟨π,_⟩ := stage_action ρ u hρ h.tower.le h.inter
  let A := K⟮(u i : Ω)⟯
  have hi := (IsGalois.integral K (u i)).map L.val
  letI : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional hi
  have hd : (minpoly K (u i : Ω)).natDegree = 7 := by
    change (minpoly K (L.val (u i))).natDegree = _
    rw [minpoly.algHom_eq L.val L.val.injective,
      ← IntermediateField.adjoin.finrank (IsGalois.integral K (u i))]
    exact degree_seven ρ hρ hu i
  have ha : finrank K A = 7 := (IntermediateField.adjoin.finrank hi).trans hd
  let v : A := AdjoinSimple.gen K (u i : Ω)
  have he : (minpoly K v).natDegree = 7 :=
    (congrArg natDegree (minpoly.algHom_eq A.val A.val.injective v)).symm.trans hd
  obtain ⟨hv,hw⟩ := outside he
  exact two_arrows h π ha hv hw

end Septic.Sharp
