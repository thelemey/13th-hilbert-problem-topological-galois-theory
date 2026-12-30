import Septic.QuarticMotionBlockExteriorOrbit
import Septic.QuarticMotionTangentTriple

/-! Записка 62. §6. Невырожденная проекция трёхмерного касательного пространства после чётной перестановки. -/
namespace Septic.QuarticMotion
open Finset Equiv Module exteriorPower
open scoped Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] [CharZero k] {q : Label → k} {a b : Label}

theorem tangent_determinant (e : Fin 4 ≃ Blocks q) (y : Fin 3 → Label → k)
    (hy : LinearIndependent k (fun i => (constantLine k Label).mkQ (y i))) :
    ∃ p : A7, (Matrix.of fun i j : Fin 3 =>
      means q (y i ∘ p.val.symm) (e j.succ) -
      means q (y i ∘ p.val.symm) (e 0)).det ≠ 0 := by
  obtain ⟨p,hp⟩ := some_triple_value hy _ (block_orbit e)
  refine ⟨p,?_⟩
  rw [block_wedge_action] at hp
  let v := fun i => (constantLine k Label).mkQ (y i)
  change pairingDual k (ModConstants k Label) 3
    (ιMulti k 3 (fun j => onCovectors k p.val (blockCovector e j))) (ιMulti k 3 v) ≠ 0 at hp
  rw [pairingDual_ιMulti_ιMulti] at hp
  exact hp

theorem all_partitions (hc : (univ.image q).card = 4) (y : Fin 3 → Label → k)
    (hy : LinearIndependent k (fun i => (constantLine k Label).mkQ (y i))) :
    ∃ (e : Fin 4 ≃ Blocks q) (p : A7), (Matrix.of fun i j : Fin 3 =>
      means q (y i ∘ p.val.symm) (e j.succ) -
      means q (y i ∘ p.val.symm) (e 0)).det ≠ 0 := by
  let e := (Fintype.equivFinOfCardEq (α:=Blocks q) ((Fintype.card_coe _).trans hc)).symm
  exact ⟨e,tangent_determinant e y hy⟩

end Septic.QuarticMotion
