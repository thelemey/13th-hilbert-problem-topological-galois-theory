import Septic.QuarticMotionBlockCovectors

/-! Записка 62. §6. Ненулевая форма проекции с нечётной симметрией. -/
namespace Septic.QuarticMotion
open Finset Equiv Module exteriorPower
open scoped Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] [CharZero k] {q : Label → k} {a b : Label}

noncomputable def blockWedge (e : Fin 4 ≃ Blocks q) :=
  ιMulti k 3 (blockCovector e)

theorem block_wedge_pairing (e : Fin 4 ≃ Blocks q) :
    pairingDual k (ModConstants k Label) 3 (blockWedge e)
      (ιMulti k 3 (blockUnit e)) = 1 := by
  rw [blockWedge,pairingDual_ιMulti_ιMulti]
  have he : Matrix.of (fun i j => blockCovector e j (blockUnit e i)) =
      (1 : Matrix (Fin 3) (Fin 3) k) := by
    ext i j
    rw [Matrix.of_apply,blockCovector_unit,Matrix.one_apply]
  rw [he,Matrix.det_one]

theorem block_wedge_ne (e : Fin 4 ≃ Blocks q) : blockWedge e ≠ 0 := by
  intro hh
  have he := block_wedge_pairing e
  rw [hh,map_zero,LinearMap.zero_apply] at he
  exact zero_ne_one he

theorem block_fixed (h : q a = q b) (e : Fin 4 ≃ Blocks q) :
    exteriorPower.map 3 (onCovectors k (swap a b)) (blockWedge e) = blockWedge e := by
  rw [blockWedge,map_apply_ιMulti]
  exact congrArg (ιMulti k 3) (funext fun i => blockCovector_fixed h e i)

end Septic.QuarticMotion
