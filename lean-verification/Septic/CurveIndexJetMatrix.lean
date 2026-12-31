import Septic.CurveIndexJetParameters
import Septic.CurveIndexSurfaceCompletion
import Septic.MotionsPointAction

/-! Записка 04. §7, лемма 4. Построение поля универсальной инцидентности с общими коэффициентами. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k E M J I : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] [Fintype I] [Fintype J]
    {A : I × J → M} {b : J} {v : J → E}

theorem generic_rows (hb : v b ≠ 0)
    (hr : #I ≤ Algebra.trdeg k (adjoin k (Set.range (fun j => v j / v b)))) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : Algebra k M) (_ : IsScalarTower k E M)
      (A : I × J → M), Through A v ∧ AlgebraicIndependent k A ∧
      AlgebraicIndependent E (offColumn A b) ∧ adjoin E (Set.range (offColumn A b)) = ⊤ := by
  obtain ⟨L,_,_,_,z,hz⟩ := extra_variables E (I × {j : J // j ≠ b})
  let N := adjoin E (Set.range z)
  letI : Algebra k N := ((algebraMap E N).comp (algebraMap k E)).toAlgebra
  letI : IsScalarTower k E N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let y := innerPoint E z
  have hi : AlgebraicIndependent E y := AlgebraicIndependent.of_comp N.val hz
  let A (p : I × J) : N :=
    if h : p.2 = b then aeval y (solvedColumn I v b p.1) else y (p.1,⟨p.2,h⟩)
  have he : offColumn A b = y := by
    funext p
    simp [A,offColumn,p.2.property]
  have hu : Through A v := by
    apply (solved_iff hb).mpr
    intro i
    rw [he]
    unfold A
    rw [dif_pos (show (i,b).2 = b from rfl)]
  refine ⟨N,_,_,_,inferInstance,A,hu,through_independent hu hb hr (by rwa [he]),?_,?_⟩
  · rwa [he]
  rw [he]
  exact inner_generate E z

end Septic.CurveIndex
