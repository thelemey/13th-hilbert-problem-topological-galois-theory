import Septic.PointedDescent
import Septic.ThreeTwists

/-! Записка 49, §4. Подготовка всех трёх отмеченных кубик на одном
полном этапе с явной границей степени над исходным полем этапа. -/
namespace Septic
open WeierstrassCurve IntermediateField Module Diagram
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] [IsGalois E Ω] {a b c : Ω} {x t : Label → Ω}
    {U W : Form Ω} {z : Row Ω}

set_option maxHeartbeats 800000 in
theorem FullStage.pointed_stage (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L)
    (hρ : PermutesSeven ρ y) (s : FullStage L E) (hx : RootLabels a b c x)
    (h : RegularPencil x t U W z) (hc : ConjugatePairs E x t)
    (hj : AlgebraicIndependent k (familyJ U W z)) :
    let B := adjoin E (Set.range z)
    FiniteDimensional E B ∧ finrank E B ≤ 6 ∧ FullStage L (B.restrictScalars k) ∧
    ∃ (Q : Fin 3 → Quartic B) (q : Fin 3 → B) (_ : ∀ i, (pointed (Q i)).IsElliptic)
      (D : IntermediateField B Ω), FullStage L ((D.restrictScalars E).restrictScalars k) ∧
      FiniteDimensional E (D.restrictScalars E) ∧ finrank B D ≤ 8 ∧
      finrank E (D.restrictScalars E) ≤ 48 ∧
      ∀ i, algebraMap B Ω ∘ Q i = centered U W z i ∧
        algebraMap B Ω (q i) = ordinate U W z i ∧ (q i)^2 = Q i 0 ∧ q i ≠ 0 ∧
        (pointed (Q i)).baseChange Ω = pointed (centered U W z i) ∧
        algebraMap B Ω (pointed (Q i)).j = familyJ U W z i ∧
        ∃ C : VariableChange D,
          C • (pointed (Q i)).baseChange D = (Twist.model (pointed (Q i)).j).baseChange D := by
  intro B
  obtain ⟨π,_⟩ := stage_action ρ y hρ s.tower.le s.inter
  have sb := s.label_stage π h hc
  obtain ⟨hf,_,hb,_⟩ := h.label_order hc
  obtain ⟨Q,q,he,hm⟩ := h.pointed_models hc hx
  let V : Fin 3 → WeierstrassCurve B := fun i => pointed (Q i)
  letI : ∀ i, (V i).IsElliptic := he
  have hv (i) : algebraMap B Ω (V i).j = familyJ U W z i := (hm i).2.2.2.2.2
  have hn (i) : (V i).j ≠ 0 := by
    intro hz
    apply hj.transcendental i
    rw [← hv,hz,map_zero]
    exact isAlgebraic_zero
  have ht (i) : (V i).j ≠ 1728 := by
    intro hz
    apply hj.transcendental i
    rw [← hv,hz,map_ofNat]
    exact isAlgebraic_nat 1728
  obtain ⟨D,sD,hfD,hd,hh⟩ := FullStage.untwist ρ y hρ sb V hn ht
  let A : IntermediateField B Ω := D
  letI : FiniteDimensional B A := hfD
  let et := A.algebra' (R' := E)
  letI : Algebra E A := et
  letI : SMul E A := et.toSMul
  letI : Module E A := inferInstanceAs (Module E (A.restrictScalars E))
  letI : IsScalarTower E B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [Fintype.card_fin] at hd
  refine ⟨hf,hb,sb,Q,q,he,A,sD,FiniteDimensional.trans E B A,hd,?_,fun i => ?_⟩
  · change finrank E A ≤ 48
    rw [← finrank_mul_finrank E B A]
    exact Nat.mul_le_mul hb hd
  · obtain ⟨hQ,hq,hs,hn',heq,hj'⟩ := hm i
    exact ⟨hQ,hq,hs,hn',heq,hj',hh i⟩

end Septic
