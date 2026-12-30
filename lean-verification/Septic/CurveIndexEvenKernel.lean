import Septic.CurveIndexManyValues
import Mathlib.GroupTheory.Perm.Sign

/-! Записка 04. §7. Тривиальность ядра действия на значениях при потере одной координаты. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} {m n : ℕ} {x : Fin n → k}

theorem distinct_off {i j : Fin n} (hc : n ≤ (univ.image x).card + 1)
    (hij : i ≠ j) (he : x i = x j) : Set.InjOn x (univ.erase i : Finset (Fin n)) := by
  apply card_image_iff.mp
  apply Nat.le_antisymm card_image_le
  have ht : univ.image x ⊆ (univ.erase i).image x := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    by_cases h : r = i
    · exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hij.symm,mem_univ _⟩,he.symm.trans (congrArg x h.symm)⟩
    exact mem_image.mpr ⟨r,mem_erase.mpr ⟨h,hr⟩,rfl⟩
  have hu := card_le_card ht
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem even_kernel {g : Perm (Fin n)} (hg : g.sign = 1)
    (hc : n ≤ (univ.image x).card + 1) (hx : ∀ i, x (g i) = x i) : g = 1 := by
  by_contra hn
  obtain ⟨i,hi⟩ : ∃ i, g i ≠ i := by
    by_contra! h
    exact hn (Equiv.ext h)
  let t := swap i (g i)
  have ht (r) : x (t r) = x r := by
    simp only [t,swap_apply_def]
    split
    · next hr => rw [hr,hx]
    split
    · next hr => rw [hr,hx]
    rfl
  have hu := distinct_off hc hi.symm (hx i).symm
  have he : t * g = 1 := by
    have hh : (t * g) i = i := by simp [t]
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j;exact hh
    have hj' : (t*g) j ≠ i := fun h => hj ((t*g).injective (h.trans hh.symm))
    exact hu (mem_erase.mpr ⟨hj',mem_univ _⟩) (mem_erase.mpr ⟨hj,mem_univ _⟩)
      ((ht (g j)).trans (hx j))
  have hs := congrArg Perm.sign he
  rw [map_mul,hg,mul_one,map_one,show t.sign = -1 from Perm.sign_swap hi.symm] at hs
  exact (by decide : (-1:ℤˣ) ≠ 1) hs

end Septic.CurveIndex
