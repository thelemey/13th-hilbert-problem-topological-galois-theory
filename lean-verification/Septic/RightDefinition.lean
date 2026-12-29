import Septic.RightChoice

/-! Записка 50. Спуск d в поле определения неупорядоченного множества семи квадратов. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter

theorem permuted_cross (k : Type) [Field k] [Algebra k M] (ht : Function.Injective t)
    (f : Equiv.Perm Label) : crossField k (t ∘ f) = crossField k t := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact cross_mem k ht (f i) (f 0) (f 1) (f 2)
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have hh := cross_mem k (ht.comp f.injective) (f.symm i) (f.symm 0) (f.symm 1) (f.symm 2)
  simpa only [cross,Function.comp_apply,Equiv.apply_symm_apply,normalized] using hh

theorem RightChoice.permute (h : RightChoice k z t d r) (hz : Function.Injective z)
    (f : Equiv.Perm Label) : RightChoice k (z ∘ f) (t ∘ f) d r := by
  refine ⟨h.scale,h.regular,?_,?_,fun i => h.values (f i)⟩
  · unfold crossRank
    rw [permuted_cross k (h.inj hz)]
    exact h.rank
  intro i j l m a b c e g n
  exact h.free (f i) (f j) (f l) (f m) (f.injective.ne a) (f.injective.ne b)
    (f.injective.ne c) (f.injective.ne e) (f.injective.ne g) (f.injective.ne n)

def StableSet (D : IntermediateField k M) (z : Label → M) : Prop :=
  ∀ σ : M ≃ₐ[D] M, ∃ f : Equiv.Perm Label, σ ∘ z = z ∘ f

theorem RightChoice.defined [CharZero k] [CharZero M] [IsAlgClosed M]
    (h : RightChoice k z t d r) (hi : Function.Injective z) (hr : 3 ≤ crossRank k z)
    (hs : StableSet D z) : d ∈ D := by
  apply fixed_over
  intro σ
  obtain ⟨f,hf⟩ := hs σ
  have hh : RightChoice k (σ ∘ z) (σ ∘ t) (σ d) (σ r) := h.map (σ.restrictScalars k).toAlgHom
  rw [hf] at hh
  have he : crossRank k (z ∘ f) = crossRank k z := by
    unfold crossRank
    rw [permuted_cross k hi]
  exact hh.unique (h.permute hi f) (hi.comp f.injective) (hr.trans_eq he.symm)

end Septic.Descent
