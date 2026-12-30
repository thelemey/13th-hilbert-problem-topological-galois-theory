import Septic.MotionsInvariantClass
import Septic.SurfaceBase
import Septic.FreeParameter

/-! Записка 61. §6. Две независимые координаты на факторе. Первая непостоянна над исходным полем. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k E G : Type} [Field k] [Field E] [Group G] [Algebra k E]
    {n : ℕ} {y : Fin n → E} {i j : Fin n} {ρ : G →* (E ≃ₐ[k] E)}

variable {L : Type} [Field L] [Algebra L E] [Algebra k L] [IsScalarTower k L E]
    [Finite G] {D : IntermediateField k E}

omit [Algebra k L] [IsScalarTower k L E] in
theorem fixed_over_base (hs : ∀ g, ∀ a ∈ D, ρ g a ∈ D)
    (hg : adjoin L (D : Set E) = ⊤) (he : ¬ Algebra.IsAlgebraic L E) :
    ∃ a ∈ D, (∀ g, ρ g a = a) ∧ Transcendental L a := by
  by_contra! h
  have hh : adjoin L (D : Set E) ≤ algebraicClosure L E := by
    apply adjoin_le_iff.mpr
    intro a ha
    exact mem_algebraicClosure_iff.mpr (descend_fixed hs (T:=L)
      (fun z hz hf => by_contra (h z hz hf)) a ha)
  rw [hg] at hh
  exact he ⟨fun z => mem_algebraicClosure_iff.mp (hh (show z ∈ (⊤ : IntermediateField L E) from trivial))⟩

theorem fixed_pair (hs : ∀ g, ∀ a ∈ D, ρ g a ∈ D)
    (hg : adjoin L (D : Set E) = ⊤) (he : ¬ Algebra.IsAlgebraic L E)
    (hd : 2 ≤ Algebra.trdeg k D) :
    ∃ a ∈ D, ∃ b ∈ D, (∀ g, ρ g a = a) ∧ (∀ g, ρ g b = b) ∧
      Transcendental L a ∧ AlgebraicIndependent k ![a,b] := by
  obtain ⟨a,ha,ha',ht⟩ := fixed_over_base hs hg he
  have ht' : Transcendental k a := fun h => ht (h.tower_top L)
  suffices hh : ∃ b ∈ D, (∀ g, ρ g b = b) ∧ Transcendental k⟮a⟯ b by
    obtain ⟨b,hb,hb',hu⟩ := hh
    exact ⟨a,ha,b,hb,ha',hb',ht,independent_pair_iff.mpr
      ⟨(independent_pair_iff.mpr ⟨ht',hu⟩).transcendental 0,exchange_transcendental ht' hu⟩⟩
  by_contra! h
  let C := algebraicClosure k⟮a⟯ E
  have hl : D ≤ C.restrictScalars k :=
    fun {b} hb => mem_algebraicClosure_iff.mpr (descend_fixed hs (T:=k⟮a⟯)
      (fun z hz hf => by_contra (h z hz hf)) b hb)
  letI : FaithfulSMul k⟮a⟯ C := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (algebraMap k⟮a⟯ C).injective
  have hk : Algebra.trdeg k C = 1 := by
    rw [← trdeg_add_eq k k⟮a⟯,trdeg_eq_zero (R:=k⟮a⟯),add_zero,trdeg_singleton ht']
  have hb : 2 ≤ Algebra.trdeg k C :=
    hd.trans (trdeg_le_of_injective (inclusion hl) (inclusion hl).injective)
  rw [hk] at hb
  norm_num at hb

end Septic.Motions
