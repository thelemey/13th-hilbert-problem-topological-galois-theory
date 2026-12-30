import Septic.QuarticMotionBlockWedge
import Septic.QuarticMotionDualOrbit

/-! Записка 62. §6. Орбита формы разностей средних для каждого разбиения на четыре блока. -/
namespace Septic.QuarticMotion
open Finset Equiv Module exteriorPower
open scoped Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] [CharZero k] {q : Label → k} {a b : Label}

theorem block_orbit (e : Fin 4 ≃ Blocks q) :
    Submodule.span k (Set.range fun p : A7 => dualThirdAction k p.val (blockWedge e)) = ⊤ := by
  have hc : (univ.image q).card = 4 := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  obtain ⟨i,j,hi,hj⟩ := some_collision hc
  exact dual_even_orbit (block_wedge_ne e) (Perm.sign_swap hi) (block_fixed hj e)

theorem block_wedge_action (p : Perm Label) (e : Fin 4 ≃ Blocks q) :
    dualThirdAction k p (blockWedge e) =
      ιMulti k 3 (fun j => onCovectors k p (blockCovector e j)) := by
  rw [dualThirdAction,blockWedge,map_apply_ιMulti]
  rfl

end Septic.QuarticMotion
