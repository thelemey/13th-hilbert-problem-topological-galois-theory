import Septic.HasseResidueIndependent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 55. §7. При совпадении границ степени подъёмы базиса образуют целый базис. Перестановка, совместимая с редукцией на базисе, совместима на всём поле. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}
open Module
variable [FiniteDimensional K M]
    (h : BaseResidue K k V) (hu : ∀ i, Reduces V (u i) (z i))
    (hz : LinearIndependent k z) (hn : finrank K M ≤ Fintype.card ι)

include h hu hz hn

theorem BaseResidue.degree : finrank K M = Fintype.card ι :=
  le_antisymm hn (h.independent hu hz).fintype_card_le_finrank

theorem BaseResidue.expansion {x : M} {a : Resid V} (hx : Reduces V x a) :
    ∃ (f : ι → K) (g : ι → k), (∑ i, f i • u i) = x ∧ (∑ i, g i • z i) = a ∧
      ∀ i, Reduces V (algebraMap K M (f i)) (algebraMap k (Resid V) (g i)) := by
  have he := (h.degree hu hz hn).symm
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [he];exact finrank_pos)
  let b := basisOfLinearIndependentOfCardEqFinrank (h.independent hu hz) he
  let f (i : ι) := b.repr x i
  have hf : (∑ i, f i • u i) = x := by
    simpa only [f,b,coe_basisOfLinearIndependentOfCardEqFinrank] using b.sum_repr x
  obtain ⟨g,hg⟩ := h.coefficients hu hz (f:=f) (v:=a) (by rwa [hf])
  exact ⟨f,g,hf,(reduces_linear hu hg).unique (by rwa [hf]),hg⟩

theorem BaseResidue.compatible (σ : M ≃ₐ[K] M) (τ : Resid V ≃ₐ[k] Resid V)
    (ht : ∀ i, Reduces V (σ (u i)) (τ (z i))) {x : M} {a : Resid V} (hx : Reduces V x a) :
    Reduces V (σ x) (τ a) := by
  obtain ⟨f,g,hf,hg,hr⟩ := h.expansion hu hz hn hx
  rw [← hf,← hg,map_sum,map_sum]
  simp only [map_smul]
  exact reduces_linear ht hr

theorem BaseResidue.residual_span (a : Resid V) :
    ∃ g : ι → k, (∑ i, g i • z i) = a := by
  obtain ⟨x,hx⟩ := residue_surjective (R:=V) a
  obtain ⟨_,g,_,hg,_⟩ := h.expansion hu hz hn (x:=V.subtype x) (a:=a) ⟨x,rfl,hx⟩
  exact ⟨g,hg⟩

end Septic.HasseWitt
