import Septic.QuarticMotionFourMoves
import Septic.QuarticMotionFourVolumes
import Mathlib.LinearAlgebra.Pi

/-! Записка 62. §6. Детерминанты на орбите тройки в нормированной карте. -/
namespace Septic.QuarticMotion
open Equiv Finset
open scoped Classical
variable {M : Type} [Field M] {s t : Fin 4 ↪ Label} {y : Label → M}
variable {f : (Label → M) →ₗ[M] (Fin 3 → M)} {u v w : Label → M}

noncomputable def axis (M : Type) [Field M] (i : Label) : Label → M :=
  fun l => if l = i then 1 else 0

def outside (s : Fin 4 ↪ Label) (g : Perm Label) (y : Label → M) : Label → M :=
  fun l => if l ∈ Set.range s then 0 else y (g l)

def Marked (t : Fin 4 ↪ Label) (y : Label → M) (i : Fin 4) :=
  ∀ j, y (t j) = if j = i then 1 else 0

theorem Marked.move {g σ : Perm Label} {τ : Perm (Fin 4)} {i j : Fin 4}
    (hy : Marked t y j) (hs : ∀ l, σ (s l) = t (τ l)) (hg : ∀ l ∉ Set.range s, σ l = g l)
    (hi : τ i = j) : y ∘ σ = outside s g y + axis M (s i) := by
  subst j
  funext l
  by_cases h : l ∈ Set.range s
  · obtain ⟨l,rfl⟩ := h
    simp [hs,hy (τ l),outside,axis,s.injective.eq_iff]
  have hn : l ≠ s i := fun e => h ⟨i,e.symm⟩
  simp [hg l h,outside,h,axis,hn]

variable [CharZero M]

theorem marked_volume (s : Fin 4 ↪ Label) (hu : Marked t u 1) (hv : Marked t v 2)
    (hw : Marked t w 3)
    (h : ∀ σ : Perm Label, vol (f (u ∘ σ)) (f (v ∘ σ)) (f (w ∘ σ)) = 0) :
    vol (f (axis M (s 1)) - f (axis M (s 0))) (f (axis M (s 2)) - f (axis M (s 0)))
      (f (axis M (s 3)) - f (axis M (s 0))) = 0 := by
  obtain ⟨g,hg⟩ := four_moves s t
  apply four_volumes (fun i => f (axis M (s i))) (u:=f (outside s g u))
    (v:=f (outside s g v)) (w:=f (outside s g w))
  intro i j k hi hj hk
  obtain ⟨τ,h₁,h₂,h₃⟩ := move_three hi hj hk
  obtain ⟨σ,hs,hh⟩ := hg τ
  have he := h σ
  rwa [hu.move hs hh h₁,hv.move hs hh h₂,hw.move hs hh h₃,map_add,map_add,map_add] at he

end Septic.QuarticMotion
