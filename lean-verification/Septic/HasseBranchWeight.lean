import Septic.HasseBranchDiagonal
import Septic.HasseBranchWedgeBasis

/-! Записка 55. §4. Единственная отрицательная координата и её вклад в каждый минор. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch
variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ} (a : ι)

theorem unique_factor {R : Type} [CommRing R] (z : R) (I : Subsets ι r) :
    (∏ i, if select I i = a then z else 1) = if a ∈ I.val then z else 1 := by
  have he := prod_image (s:=univ) (g:=⇑(select I))
    (f:=fun j => if j = a then z else 1) (select I).injective.injOn
  rw [← he,select_image,prod_ite_eq']

theorem transform_minor {R : Type} [CommRing R] (σ : R →+* R) (z : R)
    (I : Subsets ι r) (v : Fin r → ι → R) :
    (Matrix.of fun i j => (if select I i = a then z else 1) * σ (v j (select I i))).det =
      (if a ∈ I.val then z else 1) * σ (Matrix.of fun i j => v j (select I i)).det := by
  rw [σ.map_det,← unique_factor a z I]
  exact Matrix.det_mul_column (fun i => if select I i = a then z else 1)
    (σ.mapMatrix (Matrix.of fun i j => v j (select I i)))

def hasLine (I : Subsets ι r) : Prop := a ∈ I.val

theorem lift_wedge_coords (v : Fin r → ι → k⟦X⟧) :
    coordinates k⟦X⟧ ι r (exteriorPower.ιMulti k⟦X⟧ r (lift (· = a) k ∘ v)) =
      lift (hasLine a) k (coordinates k⟦X⟧ ι r (exteriorPower.ιMulti k⟦X⟧ r v)) := by
  funext I
  rw [coordinates_wedge,lift_apply,coordinates_wedge]
  simp only [Function.comp_apply,lift_apply,scale,hasLine]
  convert transform_minor a (ram k).toRingHom X I v using 1 <;> congr!

theorem deck_wedge_coords (v : Fin r → ι → k⟦X⟧) :
    coordinates k⟦X⟧ ι r (exteriorPower.ιMulti k⟦X⟧ r (deck (· = a) k ∘ v)) =
      deck (hasLine a) k (coordinates k⟦X⟧ ι r (exteriorPower.ιMulti k⟦X⟧ r v)) := by
  funext I
  rw [coordinates_wedge,deck_apply,coordinates_wedge]
  simp only [Function.comp_apply,deck_apply,hasLine]
  convert transform_minor a (rescale (-1:k)) (-1) I v using 1 <;> congr!


end Branch

end Septic.HasseWitt
