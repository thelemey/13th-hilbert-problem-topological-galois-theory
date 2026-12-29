import Septic.FrobeniusInvariants

/-! Записка 54. §6. Равносильность равенства B(X)=0 и отсутствия ненулевых систем форм. -/
namespace Septic.Frobenius
open Finset KaehlerDifferential
open scoped KaehlerDifferential Classical TensorProduct
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R] [IsAlgClosed k]
    (h : CurveField k R) (τ : A7 →* (R ≃ₐ[k] R))

variable {h τ} {t : Coefficients k R}

theorem Balanced.diagonal {k E : Type} [Field k] [CharP k 17] [AddCommGroup E] [Module k E]
    {w : Label → Label → E} (hb : Balanced w) (i : Label) : w i i = 0 := by
  apply smul_right_injective _ (two_unit k)
  change (2:k) • w i i = (2:k) • (0 : E)
  rw [smul_zero,two_smul]
  exact eq_neg_iff_add_eq_zero.mp (hb.skew i i)

theorem Balanced.erased {E : Type} [AddCommGroup E] {w : Label → Label → E}
    (hb : Balanced w) (i : Label) (hd : w i i = 0) : ∑ j ∈ univ.erase i, w i j = 0 := by
  have hh := hb.rows i
  rwa [← add_sum_erase _ _ (mem_univ i),hd,zero_add] at hh

theorem invariant_system (ht : t ∈ invariantSpace h τ) : System τ (forgetKernel (entries t)) := by
  letI := (algebraMap k R).charP (algebraMap k R).injective 17
  have hb := entries_balanced t
  have hd := hb.diagonal (k:=k)
  refine ⟨fun i => congrArg Subtype.val (hd i),
    fun i j => congrArg Subtype.val (hb.skew i j),?_,?_,
    fun i j => (kernel_mem.mp (entries t i j).property).1,
    fun i j => (kernel_mem.mp (entries t i j).property).2⟩
  · intro i
    have hh := hb.erased i (hd i)
    exact (map_sum (kernelSpace k R).subtype (entries t i) (univ.erase i)).symm.trans
      (congrArg Subtype.val hh)
  · intro g i j
    exact congrArg Subtype.val ((invariant_iff h τ t).mp ht g i j)

omit [IsAlgClosed k] in
theorem entries_zero_iff (t : Coefficients k R) :
    forgetKernel (entries t) = 0 ↔ t = 0 := by
  letI := (algebraMap k R).charP (algebraMap k R).injective 17
  rw [forget_zero]
  exact ⟨fun he => entries_injective (he.trans (map_zero entries).symm),
    fun he => he.symm ▸ map_zero entries⟩

theorem invariant_vanishes (h : CurveField k R) (τ : A7 →* (R ≃ₐ[k] R)) :
    invariantSpace h τ = ⊥ ↔ Vanishes τ := by
  constructor
  · intro he W hs
    obtain ⟨x,hx,rfl⟩ := System.realize h hs
    exact (entries_zero_iff x).mpr (show x ∈ (⊥ : Submodule k (Coefficients k R)) by rwa [← he])
  intro hv
  apply eq_bot_iff.mpr
  intro t ht
  exact (entries_zero_iff t).mp (hv _ (invariant_system ht))

theorem invariant_cartier (h : CurveField k R) (τ : A7 →* (R ≃ₐ[k] R)) :
    invariantSpace h τ = ⊥ ↔ ∀ W, CartierSystem h τ W → W = 0 := by
  rw [invariant_vanishes,vanishes_iff h]

end Septic.Frobenius
