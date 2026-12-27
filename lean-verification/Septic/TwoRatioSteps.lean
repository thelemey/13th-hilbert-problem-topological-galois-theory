import Septic.RatioReserve

/-! Записка 43, §6. Две последовательные степени 64 в модели
подполей Ω. Обе орбиты корней доступны на последнем этапе. -/
namespace Septic
open IntermediateField Module

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] [IsAlgClosed Ω]

omit [CharZero k] [IsAlgClosed Ω] in
theorem SquareOrbitAt.transfer (s : FullStage L E) {x : Label → L} (hx : Function.Injective x)
    {π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)}
    (hπ : PermutesSeven π (stageValue L E ∘ x)) (le : E ≤ F)
    {τ : A7 ≃* (stageField L F ≃ₐ[F] stageField L F)}
    (hτ : PermutesSeven τ (stageValue L F ∘ x)) {a : Label → Ω}
    (hy : SquareOrbitAt L E π a) : SquareOrbitAt L F τ a := by
  obtain ⟨y,h,hi,c,hc,he⟩ := hy
  letI := stage_galois L s.tower.le
  obtain ⟨w,hw,hj,hw',_⟩ := transfer_orbit hπ hx le hτ h hi
  exact ⟨w,hw,hj,c,hc,fun i => by rw [hw',he]⟩

omit [CharZero k] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L] in
theorem stage_generated_eq {a : Label → stageField L E} {w : Label → stageField L F}
    (hw : ∀ i, (w i : Ω) = (a i : Ω)) :
    Algebra.trdeg k (adjoin k (Set.range w)) = Algebra.trdeg k (adjoin k (Set.range a)) := by
  let f := (stageField L F).val.restrictScalars k
  let g := (stageField L E).val.restrictScalars k
  rw [← generated_rank_map f,← generated_rank_map g a,show f ∘ w = g ∘ a from funext hw]

set_option maxHeartbeats 600000 in
theorem two_ratio_steps [Algebra.IsAlgebraic (stageField L E) Ω]
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L) (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    (s : FullStage L E) (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hπ : PermutesSeven π (stageValue L E ∘ x)) (he : Algebra.trdeg k E = 3)
    {a b : Label → stageField L E} (ha : PermutesSeven π a) (hb : PermutesSeven π b)
    (hia : Function.Injective a) (hib : Function.Injective b)
    (hda : Algebra.trdeg k (adjoin k (Set.range a)) < 3)
    (hdb : Algebra.trdeg k (adjoin k (Set.range b)) < 3)
    (h : IndependentSquares (Sum.elim a b)) :
    ∃ B C : IntermediateField k Ω, Step64 E B ∧ Step64 B C ∧ FullStage L B ∧ FullStage L C ∧
      ∃ τ : A7 ≃* (stageField L C ≃ₐ[C] stageField L C),
        PermutesSeven τ (stageValue L C ∘ x) ∧ SquareOrbitAt L C τ (fun i => (a i : Ω)) ∧
        SquareOrbitAt L C τ (fun i => (b i : Ω)) := by
  obtain ⟨B,hB,v,σ,w,hσ,hw,hi,hn,hw',hy⟩ :=
    first_ratio_step ρ x hρ hx s π hπ he ha hb hia hib hda h
  have ht := v.tower.trdeg.trans (s.tower.trdeg.symm.trans he)
  have hd := (stage_generated_eq hw').trans_lt hdb
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (w i : Ω) (by decide : 0 < 2)
  obtain ⟨R,hR,hs,hF,_,hz⟩ := ratio_step v hx σ hσ hw hi hd ht hn (u := u) hu
  obtain ⟨τ,hτ⟩ := stage_action ρ x hρ hF.tower.le hF.inter
  refine ⟨B,_,hB,⟨hs,R,rfl,hR⟩,v,hF,τ,hτ,hy.transfer v hx hσ hs.le hτ,?_⟩
  have heq : (fun i => (b i : Ω)) = fun i => (w i : Ω) := (funext hw').symm
  rw [heq]
  exact hz τ hτ

end Septic
