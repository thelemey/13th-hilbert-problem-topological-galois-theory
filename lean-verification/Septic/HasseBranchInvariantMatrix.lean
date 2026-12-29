import Septic.HasseBranchSimple

/-! Записка 55. §4. Спуск шести столбцов через единственный множитель z. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch
open Matrix
variable {x : Label → k⟦X⟧}
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

theorem chart_natural (y : Label → k⟦X⟧) (i : Fin 6) :
    rescale (-1:k) (chart k⟦X⟧ y i) =
      chart k⟦X⟧ (fun j => rescale (-1:k) (y j)) i := by
  simp only [chart,LinearMap.coe_mk,AddHom.coe_mk]
  split_ifs <;> simp only [map_add,map_sub]

theorem Simple.invariant (h : Simple x) (j : Fin 6) :
    deck (· = (0:Fin 6)) k (fun i => reduced x i j) = fun i => reduced x i j := by
  let v := fun i => x i ^ (j.val+1)
  have he : (fun i => rescale (-1:k) (v i)) = v ∘ Equiv.swap 1 2 := by
    funext i
    unfold v
    rw [map_pow,h.swap]
    rfl
  funext i
  rw [deck_apply]
  change @ite k⟦X⟧ (i = (0:Fin 6)) (Classical.propDecidable _) (-1) 1 * rescale (-1:k) (chart k⟦X⟧ v i) = chart k⟦X⟧ v i
  rw [chart_natural,he,chart_swap]
  by_cases hi : i = 0 <;> simp [hi]

def Descends (x : Label → k⟦X⟧) (A : Matrix (Fin 6) (Fin 6) k⟦X⟧) : Prop :=
  ∀ j, lift (· = (0:Fin 6)) k (fun i => A i j) = fun i => reduced x i j

variable [CharP k 17]

theorem Simple.matrix (h : Simple x) : ∃! A, Descends x A := by
  choose v hv _ using fun j => descends _ _ (h.invariant j)
  refine ⟨Matrix.of fun i j => v j i,hv,?_⟩
  intro B hB
  refine Matrix.ext fun i j => ?_
  exact congrFun (lift_inj _ ((hB j).trans (hv j).symm)) i

omit [CharP k 17] in
theorem Descends.det {A : Matrix (Fin 6) (Fin 6) k⟦X⟧} (h : Descends x A) :
    (reduced x).det = X * ram k A.det := by
  let v := fun i : Fin 6 => scale (· = (0:Fin 6)) k i
  have he : reduced x = Matrix.of fun i j => v i * (ram k).mapMatrix A i j := by
    refine Matrix.ext fun i j => ?_
    exact (congrFun (h j) i).symm
  have hv : ∏ i, v i = X := by
    rw [prod_eq_single 0]
    · simp [v,scale]
    · intro i _ hi
      simp [v,scale,hi]
    simp
  rw [he,det_mul_column v ((ram k).mapMatrix A),hv,AlgHom.map_det]

theorem Simple.matrix_unit (h : Simple x) {A : Matrix (Fin 6) (Fin 6) k⟦X⟧} (hA : Descends x A) :
    IsUnit A.det := by
  obtain ⟨u,hu,he⟩ := h.reduced_det
  have hh : ram k A.det = u := mul_left_cancel₀ X_ne_zero (hA.det.symm.trans he)
  rw [isUnit_iff_constantCoeff,← constant_ram,hh,← isUnit_iff_constantCoeff]
  exact hu


end Branch

end Septic.HasseWitt
