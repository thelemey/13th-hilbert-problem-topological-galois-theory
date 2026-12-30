import Septic.CurveIndexEvenKernel
import Septic.Triples

/-! Записка 04. §7. Точки проективного полного пересечения C* и скаляр стабилизатора. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}

structure Star (x : Label → k) : Prop where
  moments : ∀ j : Fin 5, ∑ i, x i ^ (j.val+1) = 0
  nonzero : ∃ i, x i ≠ 0

def Scales (x : Label → k) (g : A7) (t : k) := ∀ i, x (g.val i) = t * x i

theorem Star.scalar_unique (h : Star x) {u : k} (ht : Scales x g t) (hu : Scales x g u) :
    t = u := by
  obtain ⟨i,hi⟩ := h.nonzero
  exact mul_right_cancel₀ hi ((ht i).symm.trans (hu i))

theorem Star.scalar_ne (h : Star x) (ht : Scales x g t) : t ≠ 0 := by
  obtain ⟨i,hi⟩ := h.nonzero
  obtain ⟨j,rfl⟩ := g.val.surjective i
  rw [ht j] at hi
  exact left_ne_zero_of_mul hi

variable [CharZero k]

theorem Star.six (h : Star x) : 6 ≤ (nonzeroValues x).card :=
  many_values h.moments h.nonzero

theorem Star.kernel (h : Star x) (ht : Scales x g 1) : g = 1 := by
  have hc := h.six.trans (card_le_card (erase_subset _ _))
  apply Subtype.ext
  exact even_kernel (x:=x) (Perm.mem_alternatingGroup.mp g.property)
    (Nat.succ_le_succ hc) (fun i => (ht i).trans (one_mul _))

theorem Star.with_zero (h : Star x) (hz : ∃ i, x i = 0) : Function.Injective x := by
  have hm : 0 ∈ univ.image x := by simpa using hz
  have hc := h.six
  rw [nonzeroValues,card_erase_of_mem hm] at hc
  suffices (univ.image x).card = (univ : Finset Label).card from
    fun _ _ he => card_image_iff.mp this (mem_univ _) (mem_univ _) he
  apply Nat.le_antisymm card_image_le
  rw [card_univ,Fintype.card_fin]
  omega

theorem Star.sixth (h : Star x) (hs : ∑ i, x i ^ 6 = 0) :
    Function.Injective x ∧ ∀ i, x i ≠ 0 := by
  have hm (j : Fin 6) : ∑ i, x i ^ (j.val+1) = 0 := by
    by_cases hj : j.val = 5
    · rw [hj];exact hs
    exact h.moments ⟨j.val,by omega⟩
  have hc := many_values hm h.nonzero
  have hu : (univ.image x).card ≤ 7 := card_image_le.trans_eq (by simp [Label])
  rw [nonzeroValues] at hc
  have ht := card_le_card (erase_subset (0:k) (univ.image x))
  have hi : (univ.image x).card = (univ : Finset Label).card := by
    rw [card_univ,Fintype.card_fin];omega
  refine ⟨fun _ _ he => card_image_iff.mp hi (mem_univ _) (mem_univ _) he,?_⟩
  intro i he
  rw [card_erase_of_mem (mem_image.mpr ⟨i,mem_univ _,he⟩)] at hc
  omega

end Septic.CurveIndex
