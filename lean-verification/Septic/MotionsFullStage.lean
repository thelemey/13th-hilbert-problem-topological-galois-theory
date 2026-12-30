import Septic.MotionsSufficient

/-! Записка 61. §7. Связь поля этапа, поля разложения и общего алгебраического замыкания. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

variable {E : IntermediateField k Ω} {P : E[X]} {i j : Label}

set_option maxHeartbeats 600000 in
omit [CharZero k] in
theorem on_full_stage (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (s : FullStage (septicField k a b c x) E)
    (hp : 0 < P.natDegree) (hl : P.natDegree < 7) (hij : i ≠ j) :
    Function.Injective (labels x P) ∧ 0 < affRank k (labels x P) i j ∧
    (affRank k (labels x P) i j ≤ 2 →
      SolvableByTower (orientedBase k a b c x) (septicField k a b c x)) := by
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  let M := stageField L E
  let Y := stageValue L E ∘ y
  letI := stage_galois L s.tower.le
  obtain ⟨π,hπ⟩ := stage_action ρ y hρ s.tower.le s.inter
  have hinj : Function.Injective Y := fun _ _ he => hx.inj (congrArg M.val he)
  obtain ⟨hu,ha,hc⟩ := full_polynomial (k:=k) π hπ hinj hp hl hij
  let e := M.val.restrictScalars k
  have he : labels x P = e ∘ labels Y P := labels_map M.val Y P
  rw [he,affine_map]
  refine ⟨e.injective.comp hu,ha,?_⟩
  intro hr
  have hd := (drops_iff_compression π Ω).mpr (hc hr)
  exact ⟨_,s.tower.snoc (solve_of_drop ρ y hρ s.tower s.inter hd),le_sup_right⟩

end Septic.Motions
