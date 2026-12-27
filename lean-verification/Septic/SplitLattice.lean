import Septic.SplitSpan

/-! Записка 48. Проверка сумм, пересечений и принадлежности
после перехода к семи координатам. -/
namespace Septic
open Module
open scoped TensorProduct
variable {E A M : Type} [Field E] [Field A] [Field M] [Algebra E A] [Algebra E M]
    (σ : Label ↪ (A →ₐ[E] M))
variable {W V : Submodule E A}

theorem splitSpan_mono (h : W ≤ V) : splitSpan σ W ≤ splitSpan σ V :=
  (splitSpan_le σ).mpr fun _ ha => slots_mem σ (h ha)

theorem splitSpan_sup (W V : Submodule E A) :
    splitSpan σ (W ⊔ V) = splitSpan σ W ⊔ splitSpan σ V := by
  refine le_antisymm ((splitSpan_le σ).mpr ?_)
    (sup_le (splitSpan_mono σ le_sup_left) (splitSpan_mono σ le_sup_right))
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
  exact Submodule.mem_sup.mpr ⟨_,slots_mem σ hb,_,slots_mem σ hc,
    funext fun i => (map_add (σ i) b c).symm⟩

variable [FiniteDimensional E A] (hd : finrank E A = 7)
include hd

theorem splitSpan_inf (W V : Submodule E A) :
    splitSpan σ (W ⊓ V) = splitSpan σ W ⊓ splitSpan σ V := by
  apply Submodule.eq_of_le_of_finrank_eq
    (le_inf (splitSpan_mono σ inf_le_left) (splitSpan_mono σ inf_le_right))
  have he := Submodule.finrank_sup_add_finrank_inf_eq (splitSpan σ W) (splitSpan σ V)
  rw [← splitSpan_sup,splitSpan_rank σ hd,splitSpan_rank σ hd,splitSpan_rank σ hd] at he
  rw [splitSpan_rank σ hd]
  exact Nat.add_left_cancel ((Submodule.finrank_sup_add_finrank_inf_eq W V).trans he.symm)

theorem splitSpan_top (W : Submodule E A) :
    splitSpan σ W = ⊤ ↔ W = ⊤ := by
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [← splitSpan_rank σ hd,h,finrank_top,finrank_pi,Fintype.card_fin,hd]
  · rintro rfl
    apply Submodule.eq_top_of_finrank_eq
    rw [splitSpan_rank σ hd,finrank_top,finrank_pi,Fintype.card_fin,hd]

theorem splitSpan_reflect (h : splitSpan σ W ≤ splitSpan σ V) : W ≤ V := by
  have he : finrank E (W ⊓ V : Submodule E A) = finrank E W := by
    rw [← splitSpan_rank σ hd,splitSpan_inf σ hd,inf_eq_left.mpr h,splitSpan_rank σ hd]
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left he)

theorem slots_mem_iff {a : A} : slots σ a ∈ splitSpan σ W ↔ a ∈ W := by
  refine ⟨fun h => ?_,slots_mem σ⟩
  apply (Submodule.span_singleton_le_iff_mem _ _).mp
  apply splitSpan_reflect σ hd
  refine (splitSpan_le σ).mpr (fun u hu => ?_)
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have he : slots σ (b • a) = algebraMap E M b • slots σ a := by
    funext i
    simp [slots,Algebra.smul_def]
  rw [he]
  exact Submodule.smul_mem _ _ h

end Septic
