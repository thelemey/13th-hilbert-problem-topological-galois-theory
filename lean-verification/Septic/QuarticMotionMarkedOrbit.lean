import Septic.QuarticMotionVolumeSpan

/-! Записка 62. §6. Выделение ненулевого объёма на орбите при произвольной проекции ранга три. -/
namespace Septic.QuarticMotion
open Equiv Finset
open scoped Classical
variable {M : Type} [Field M] {s t : Fin 4 ↪ Label} {y : Label → M}
variable {f : (Label → M) →ₗ[M] (Fin 3 → M)} {u v w : Label → M}

variable [CharZero M]

theorem differences_vanish (hu : Marked t u 1) (hv : Marked t v 2) (hw : Marked t w 3)
    (h : ∀ σ : Perm Label, vol (f (u ∘ σ)) (f (v ∘ σ)) (f (w ∘ σ)) = 0)
    (i j k : Label) :
    vol (f (axis M i) - f (axis M 0)) (f (axis M j) - f (axis M 0))
      (f (axis M k) - f (axis M 0)) = 0 := by
  by_cases hh : i = 0 ∨ j = 0 ∨ k = 0 ∨ i = j ∨ i = k ∨ j = k
  · exact repeated_volume (fun l => f (axis M l)) hh
  push Not at hh
  obtain ⟨hi,hj,hk,hij,hik,hjk⟩ := hh
  let s : Fin 4 ↪ Label := ⟨![0,i,j,k],by
    intro l m
    fin_cases l <;> fin_cases m <;>
      simp [hi,hj,hk,hij,hik,hjk,Ne.symm hi,Ne.symm hj,Ne.symm hk,Ne.symm hij,Ne.symm hik,
        Ne.symm hjk]⟩
  exact marked_volume s hu hv hw h

theorem marked_orbit (hu : Marked t u 1) (hv : Marked t v 2) (hw : Marked t w 3)
    (hf : f 1 = 0) (hs : Function.Surjective f) :
    ∃ σ : Perm Label, vol (f (u ∘ σ)) (f (v ∘ σ)) (f (w ∘ σ)) ≠ 0 := by
  by_contra! h
  have hh (x y z : Label → M) : vol (f x) (f y) (f z) = 0 := by
    apply extend_vol hf
    intro k
    apply extend_vol hf
    intro j
    apply extend_vol hf
    intro i
    exact differences_vanish hu hv hw h i j k
  obtain ⟨x,hx⟩ := hs ![1,0,0]
  obtain ⟨y,hy⟩ := hs ![0,1,0]
  obtain ⟨z,hz⟩ := hs ![0,0,1]
  have he := hh x y z
  rw [hx,hy,hz] at he
  norm_num [vol] at he
  exact one_ne_zero he

end Septic.QuarticMotion
