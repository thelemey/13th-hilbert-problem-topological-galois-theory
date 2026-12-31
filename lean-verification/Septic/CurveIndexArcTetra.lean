import Septic.CurveIndexArcPerm
import Mathlib.Data.Fin.VecNotation

/-! Записка 04. §2, лемма 3. Четыре сливающихся значения в координатах характеров четверной группы. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}
open Equiv
variable {R : Type} [CommRing R] {u v z : F} {ω : k}

def fourSigns (x y z : R) : Fin 4 → R :=
  ![1+x+y+z,1+x-y-z,1-x+y-z,1-x-y+z]

noncomputable def tetraHead (u v : F) : Fin 4 → F⟦X⟧ :=
  fourSigns X (C u * X^2) (C v * X)

theorem tetra_center (u v : F) (i : Fin 4) : constantCoeff (tetraHead u v i) = 1 := by
  fin_cases i <;> simp [tetraHead,fourSigns]

theorem tetra_half (k : Type) [Field k] [Algebra k F] (u v : F) (i : Fin 4) :
    actSeries (-1) (1 : F ≃ₐ[k] F) (tetraHead u v i) = tetraHead u v (headHalf i) := by
  have he : headHalf i = ![2,3,0,1] i := by fin_cases i <;> decide
  rw [he]
  fin_cases i <;> simp [tetraHead,fourSigns,actSeries_C,actSeries_X] <;> ring

theorem tetra_flip (hu : β u = -u) (hv : β v = -v) (i : Fin 4) :
    actSeries 1 β (tetraHead u v i) = tetraHead u v (headFlip i) := by
  have he : headFlip i = ![1,0,3,2] i := by fin_cases i <;> decide
  rw [he]
  fin_cases i <;> simp [tetraHead,fourSigns,actSeries_C,actSeries_X,hu,hv] <;> ring

end Septic.CurveIndex
