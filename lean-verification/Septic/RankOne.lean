import Septic.CrossRank
import Septic.RankTwo
import Septic.SquareOrbit
import Septic.OrbitTransfer

/-! Записки 39 и 43. Ранг один равносилен разрешимости с возможной
сменой этапа. Для необходимости достаточно одной стороны квадрата. -/
namespace Septic
open IntermediateField

theorem rank_fractional {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {A B C D : M} (hd : A*D-B*C ≠ 0) (hw : ∀ j, C*y j+D ≠ 0) :
    crossRank k (fractional A B C D ∘ y) = crossRank k y := by
  have he : normalized (fractional A B C D ∘ y) = normalized y :=
    funext fun i => cross_fractional hd hw i 0 1 2
  unfold crossRank crossField
  rw [he]

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3)

include hρ hx hf ht in
theorem tower_iff_rank_one :
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (y : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ x) ∧ PermutesSeven π y ∧
        Function.Injective y ∧ crossRank k y = 1 := by
  rw [tower_iff_curve_field ρ x hρ hx hf ht]
  constructor
  · rintro ⟨E,v,π,hπ,D,hd,hs,hj⟩
    letI := stage_galois L v.tower.le
    letI := Finite.of_equiv A7 π.toEquiv
    letI := IsGalois.finiteDimensional_of_finite E (stageField L E)
    obtain ⟨_,y,_,_,_,hi,hy,hg⟩ := centered_orbit π hπ (stage_injective E hx) D hs hj
    exact ⟨E,v,π,y,hπ,hg,hi,crossRank_curve (realizes_constants π hg) hi D hd hy⟩
  · rintro ⟨E,v,π,y,hπ,hy,hi,hr⟩
    letI := stage_galois L v.tower.le
    exact ⟨E,v,π,hπ,curve_of_rank_one π hy hi hr⟩

def SquareRanks (L : IntermediateField K Ω) (x : Label → L) (r s : Cardinal) : Prop :=
  ∃ E : IntermediateField k Ω, FullStage L E ∧
    ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (y : Label → stageField L E),
      PermutesSeven π (stageValue L E ∘ x) ∧ PermutesSeven π y ∧
      Function.Injective y ∧ crossRank k y = r ∧ crossRank k (fun i => y i ^ 2) = s

include hρ hx hf ht in
theorem solution_of_square_ranks {r s : Cardinal} (h : SquareRanks L x r s)
    (hone : r = 1 ∨ s = 1) : SolvableByTower K L := by
  apply (tower_iff_rank_one ρ x hρ hx hf ht).mpr
  obtain ⟨E,v,π,y,hπ,hy,hi,hr,hs⟩ := h
  rcases hone with h|h
  · exact ⟨E,v,π,y,hπ,hy,hi,hr.trans h⟩
  · exact ⟨E,v,π,_,hπ,PermutesSeven.square π hy,
      square_injective (realizes_constants (k := k) π hy) hi,hs.trans h⟩

end Septic
