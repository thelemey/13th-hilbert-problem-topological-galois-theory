import Septic.QuarticMotionRatioVolume

/-! Записка 62. §6. Инвариантность проективной независимости при вложении полей. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}
variable {k : Type} [Field k] [Algebra k M] {D E : Derivation k M M}

variable {N : Type} [Field N] [Algebra k N] [CharZero M] [CharZero N]

theorem Big.map (h : Big k u) (f : M →ₐ[k] N) : Big k (f ∘ u) := by
  obtain ⟨i,j,l,hi,hh⟩ := h.independent
  apply big_of_ratios (i:=i) (j:=j) (l:=l)
  · exact (map_ne_zero_iff f f.injective).mpr hi
  have he : ![(f ∘ u) j / (f ∘ u) i,(f ∘ u) l / (f ∘ u) i] =
      f ∘ ![u j / u i,u l / u i] := by
    funext a
    fin_cases a <;> simp
  rw [he,f.algebraicIndependent_iff f.injective]
  exact hh

theorem Big.of_map (f : M →ₐ[k] N) (h : Big k (f ∘ u)) : Big k u := by
  obtain ⟨i,j,l,hi,hh⟩ := h.independent
  apply big_of_ratios (i:=i) (j:=j) (l:=l)
  · exact (map_ne_zero_iff f f.injective).mp hi
  have he : ![(f ∘ u) j / (f ∘ u) i,(f ∘ u) l / (f ∘ u) i] =
      f ∘ ![u j / u i,u l / u i] := by
    funext a
    fin_cases a <;> simp
  rwa [he,f.algebraicIndependent_iff f.injective] at hh

end Septic.QuarticMotion
