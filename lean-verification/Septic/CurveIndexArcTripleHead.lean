import Septic.CurveIndexArcPerm
import Mathlib.Data.Fin.VecNotation

/-! Записка 04. §2, лемма 3. Слияние трёх значений при свободном четвёртом. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}
open Equiv
variable {R : Type} [CommRing R] {u v z : F} {ω : k}

def threeModes (e x y t : R) : Fin 4 → R :=
  ![1+x+y,1+e*x+e^2*y,1+e^2*x+e*y,t]

noncomputable def tripleHead (e u v : F) : Fin 4 → F⟦X⟧ :=
  threeModes (C e) X (C u * X^2) (C v)

theorem triple_center (e u v : F) :
    constantCoeff ∘ tripleHead e u v = ![1,1,1,v] := by
  funext i
  fin_cases i <;> simp [tripleHead,threeModes]

theorem triple_first (k : Type) [Field k] [Algebra k F] {e : F} (he : e^3 = 1)
    (u v : F) (i : Fin 4) :
    actSeries e (1 : F ≃ₐ[k] F) (tripleHead e u v i) = tripleHead e u v (headCycle i) := by
  have hh : headCycle i = ![1,2,0,3] i := by fin_cases i <;> decide
  have h₃ : C e ^ 3 = 1 := by rw [← map_pow,he,map_one]
  rw [hh]
  fin_cases i <;> simp [tripleHead,threeModes,actSeries_C,actSeries_X]
  · ring
  · linear_combination C e * C u * X^2 * h₃
  · linear_combination (X + C u * X^2) * h₃

theorem triple_last {e : F} (he : β e = e) (hu : β u = u) (hv : β v = v) (i : Fin 4) :
    actSeries 1 β (tripleHead e u v i) = tripleHead e u v i := by
  fin_cases i <;> simp [tripleHead,threeModes,actSeries_C,actSeries_X,hu,hv,he]

end Septic.CurveIndex
