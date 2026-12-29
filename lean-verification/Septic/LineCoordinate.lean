import Septic.ExhaustPoles
import Septic.PlaceClass

/-! Записка 50. Координата поля рода нуль и её преобразования. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

def LineCoord (F : Type) [Field F] [Algebra F M] (x : M) : Prop :=
  Transcendental F x ∧ F⟮x⟯ = ⊤

theorem LineCoord.ne (h : LineCoord F x) (a : F) : x ≠ algebraMap F M a :=
  fun he => h.1 (he.symm ▸ isAlgebraic_algebraMap a)

theorem LineCoord.moved (h : LineCoord F x) (σ : M ≃ₐ[F] M) (hs : σ ≠ 1) : σ x ≠ x := by
  intro he
  apply hs
  ext y
  have hh : y ∈ F⟮x⟯ := by rw [h.2];trivial
  change σ y = y
  induction hh using adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.mp hz,he]
  | algebraMap a => exact σ.commutes a
  | add z w _ _ hz hw => rw [map_add,hz,hw]
  | inv z _ hz => rw [map_inv₀,hz]
  | mul z w _ _ hz hw => rw [map_mul,hz,hw]

theorem LineCoord.map (h : LineCoord F x) (σ : M ≃ₐ[F] M) : LineCoord F (σ x) := by
  refine ⟨fun ha => h.1 ((isAlgebraic_algHom_iff σ.toAlgHom σ.injective).mp ha),?_⟩
  have he := congrArg (fun A : IntermediateField F M => A.map σ.toAlgHom) h.2
  dsimp only at he
  rw [adjoin_map,Set.image_singleton] at he
  apply eq_top_iff.mpr
  intro a _
  change a ∈ F⟮σ.toAlgHom x⟯
  rw [he]
  exact ⟨σ.symm a,trivial,σ.apply_symm_apply a⟩

theorem LineCoord.shift (h : LineCoord F x) (a : F) : LineCoord F (x-algebraMap F M a) := by
  refine ⟨fun ha => h.1 (by simpa using ha.add (isAlgebraic_algebraMap a)),?_⟩
  let A := F⟮x-algebraMap F M a⟯
  have hx : x ∈ A := by simpa using A.add_mem (mem_adjoin_simple_self F _) (A.algebraMap_mem a)
  exact top_unique (h.2.ge.trans (adjoin_simple_le_iff.mpr hx))

theorem LineCoord.inv (h : LineCoord F x) : LineCoord F x⁻¹ :=
  ⟨inverse_transcendental h.1,(inverse_parameter F x).trans h.2⟩

variable [CharZero M] [IsAlgClosed F]

theorem LineCoord.pole (h : LineCoord F x) (hc : CurveField F M) (hv : CurvePlace F v)
    (hx : 1 < v x) : SinglePole F v 1 x :=
  hc.exhaust_poles h.1 hv (by decide : 0 < 1) (by rw [h.2,IntermediateField.finrank_top])
    (by have := order_of_pole v hx;omega)

theorem line_of_zero (h : CurveField F M) (hg : gapGenus F M = 0) : ∃ x : M, LineCoord F x := by
  obtain ⟨v,hv⟩ := h.has_place
  have hn : ¬ IsGap F v 1 := by
    intro ht
    have hh := (Set.ncard_pos (h.finite_gaps hv)).mpr ⟨1,ht⟩
    rw [← h.genus_eq hv,hg] at hh
    contradiction
  obtain ⟨x,hx⟩ := not_gap hn
  exact ⟨x,hx.transcendental hv one_pos,finrank_eq_one_iff_eq_top.mp (hx.degree hv one_pos h)⟩

end Septic.Descent
