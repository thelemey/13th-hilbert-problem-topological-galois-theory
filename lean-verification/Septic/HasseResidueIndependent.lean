import Septic.HasseResidueBase

/-! Записка 55. §7. Подъём линейно независимой системы. Целость суммы равносильна целости коэффициентов. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}

variable (h : BaseResidue K k V) (hu : ∀ i, Reduces V (u i) (z i))
    (hz : LinearIndependent k z)

include h hu hz

theorem BaseResidue.leading (f : ι → K) (hf : ∃ j, f j ≠ 0) :
    ∃ (i : ι) (g : ι → k), f i ≠ 0 ∧ (∑ j, g j • z j) ≠ 0 ∧
      Reduces V ((∑ j, f j • u j) / algebraMap K M (f i)) (∑ j, g j • z j) ∧
      ∀ j, Reduces V (algebraMap K M (f j / f i)) (algebraMap k (Resid V) (g j)) := by
  obtain ⟨i,g,hi,hg,hr⟩ := h.normalize f hf
  refine ⟨i,g,hi,fun he => ?_,?_,hr⟩
  · exact one_ne_zero (hg.symm.trans (Fintype.linearIndependent_iff.mp hz g he i))
  rw [← normalize_sum]
  exact reduces_linear hu hr

theorem BaseResidue.independent : LinearIndependent K u := by
  apply Fintype.linearIndependent_iff.mpr
  intro f he j
  by_contra hn
  obtain ⟨i,g,_,hne,hr,_⟩ := h.leading hu hz f ⟨j,hn⟩
  rw [he,zero_div] at hr
  exact hne (hr.unique (Reduces.zero V))

theorem BaseResidue.coefficients {f : ι → K} {v : Resid V}
    (hv : Reduces V (∑ j, f j • u j) v) :
    ∃ g : ι → k, ∀ j, Reduces V (algebraMap K M (f j)) (algebraMap k (Resid V) (g j)) := by
  by_cases hf : ∃ j, f j ≠ 0
  · obtain ⟨i,g,hi,hne,hr,ht⟩ := h.leading hu hz f hf
    have hc := hv.div hr hne
    have hn : (∑ j, f j • u j) ≠ 0 := by
      intro he
      exact hr.ne_zero hne (by rw [he,zero_div])
    rw [div_div_eq_mul_div,mul_comm, mul_div_cancel_right₀ _ hn] at hc
    obtain ⟨b,hb⟩ := h _ _ hc
    refine ⟨fun j => g j * b,fun j => ?_⟩
    rw [map_mul,hb]
    have hm := (ht j).mul hc
    rw [← map_mul,div_mul_cancel₀ _ hi] at hm
    exact hm
  push_neg at hf
  exact ⟨fun _ => 0,fun j => by rw [hf j,map_zero,map_zero];exact Reduces.zero V⟩

end Septic.HasseWitt
