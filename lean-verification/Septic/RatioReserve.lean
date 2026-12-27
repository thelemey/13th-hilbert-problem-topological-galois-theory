import Septic.RatioStep
import Septic.RankTransport
import Septic.SecondBlock

/-! Записка 43, §6. Первый шаг выполняется с сохранением
независимости второго блока квадратных классов. -/
namespace Septic
open IntermediateField Module

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] [IsAlgClosed Ω]

def Step64 (E F : IntermediateField k Ω) : Prop :=
  Step E F ∧ ∃ P : IntermediateField E Ω, P.restrictScalars k = F ∧ finrank E P = 64

def SquareOrbitAt (L : IntermediateField K Ω) (B : IntermediateField k Ω)
    (τ : A7 ≃* (stageField L B ≃ₐ[B] stageField L B)) (a : Label → Ω) : Prop :=
  ∃ y : Label → stageField L B, PermutesSeven τ y ∧ Function.Injective y ∧
    ∃ c : Ω, c ≠ 0 ∧ ∀ i, (y i : Ω)^2 = c * a i

omit [CharZero k] [IsGalois K L] in
theorem second_after_ratio [Algebra.IsAlgebraic (stageField L E) Ω]
    {a b : Label → stageField L E} (h : IndependentSquares (Sum.elim a b))
    {u : Label → Ω} (hu : ∀ i, u i ^ 2 = (a i : Ω)) {F : IntermediateField k Ω}
    (hl : ∀ z ∈ stageField L F, z ∈ ratioField (stageField L E) u)
    {w : Label → stageField L F} (hw : ∀ i, (w i : Ω) = (b i : Ω)) :
    IndependentSquares w := by
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (b i : Ω) (by decide : 0 < 2)
  exact second_block h (x := u) hu (y := v) hv (stageField L F).val.toRingHom
    (fun z => hl z z.property) hw

set_option maxHeartbeats 600000 in
theorem first_ratio_step [Algebra.IsAlgebraic (stageField L E) Ω]
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L) (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    (s : FullStage L E) (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hπ : PermutesSeven π (stageValue L E ∘ x)) (he : Algebra.trdeg k E = 3)
    {a b : Label → stageField L E} (ha : PermutesSeven π a) (hb : PermutesSeven π b)
    (hia : Function.Injective a) (hib : Function.Injective b)
    (hd : Algebra.trdeg k (adjoin k (Set.range a)) < 3)
    (h : IndependentSquares (Sum.elim a b)) :
    ∃ F : IntermediateField k Ω, Step64 E F ∧ FullStage L F ∧
      ∃ (τ : A7 ≃* (stageField L F ≃ₐ[F] stageField L F)) (w : Label → stageField L F),
        PermutesSeven τ (stageValue L F ∘ x) ∧ PermutesSeven τ w ∧ Function.Injective w ∧
        IndependentSquares w ∧ (∀ i, (w i : Ω) = (b i : Ω)) ∧
        SquareOrbitAt L F τ (fun i => (a i : Ω)) := by
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (a i : Ω) (by decide : 0 < 2)
  obtain ⟨B,hB,hs,hF,hl,hy⟩ := ratio_step s hx π hπ ha hia hd he h.first (u := u) hu
  obtain ⟨τ,hτ⟩ := stage_action ρ x hρ hF.tower.le hF.inter
  letI := stage_galois L s.tower.le
  obtain ⟨w,hw,hi,hw',_⟩ := transfer_orbit hπ hx hs.le (τ := τ) hτ hb hib
  exact ⟨_,⟨hs,B,rfl,hB⟩,hF,τ,w,hτ,hw,hi,second_after_ratio h hu hl hw',hw',hy τ hτ⟩

end Septic
