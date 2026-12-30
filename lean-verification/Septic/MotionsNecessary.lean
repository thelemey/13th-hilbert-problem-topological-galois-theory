import Septic.MotionsFromCurve
import Septic.MotionsTable
import Septic.SepticGroup

/-! Записка 61. §7. Необходимость степени 4 или 5 на полном допустимом этапе ориентированной септики. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def FourFive (k : Type) [Field k] [Algebra k Ω] (a b c : Ω) (x : Label → Ω) : Prop :=
  ∃ E : IntermediateField k Ω, FullStage (septicField k a b c x) E ∧
    ∃ P : E[X], (P.natDegree = 4 ∨ P.natDegree = 5) ∧ rank k (labels x P) ≤ 2

omit [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] in
theorem four_or_five (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) {E : IntermediateField k Ω} {P : E[X]}
    (hp : 0 < P.natDegree) (hl : P.natDegree ≤ 5) (hr : rank k (labels x P) ≤ 2) :
    P.natDegree = 4 ∨ P.natDegree = 5 := by
  let B := P.map (algebraMap E Ω)
  have he : B.natDegree = P.natDegree := natDegree_map _
  have hb : values x B = labels x P := by
    funext l
    rw [values,labels,aeval_def,eval₂_eq_eval_map]
  have hh := (hamilton hi ht).lower hx.inj (hamilton_roots hx) (P:=B) (by omega)
  rw [hb,he] at hh
  omega

theorem septic_eval_over {E M : Type} [Field E] [Field M] [Algebra E M]
    {a b c : E} {x : Label → M}
    (h : RootLabels (algebraMap E M a) (algebraMap E M b) (algebraMap E M c) x)
    (l : Label) : aeval (x l) (septic a b c) = 0 := by
  simpa [septic,Septic.f] using h.roots l

set_option maxHeartbeats 600000 in
theorem necessary (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3)
    (h : SolvableByTower (orientedBase k a b c x) (septicField k a b c x)) :
    FourFive k a b c x := by
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨E,s,π,hπ,hc⟩ := (tower_iff_curve_field ρ y hρ hj (oriented_fg k a b c x)
    (oriented_trdeg hi ht x)).mp h
  let M := stageField L E
  let Y := stageValue L E ∘ y
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := stage_galois L s.tower.le
  have hinj : Function.Injective Y := fun _ _ he => hx.inj (congrArg M.val he)
  obtain ⟨U,D,hp,hl,hu,hd,hm⟩ := from_curve π hπ hinj hc
  obtain ⟨hu',T,hd',hm'⟩ := mapped_curve M.val hu hd hm
  obtain ⟨a',b',c',hf⟩ := over_coeff hx ((coeff_le_oriented k a b c x).trans s.tower.le)
  have hh (l) : aeval (x l) (septic a' b' c') = 0 := septic_eval_over hf l
  obtain ⟨P,hP,hL,hR⟩ := reduce_six (monic_septic _ _ _) (degree_septic _ _ _) hh
    hd' hm' hu' hp hl
  exact ⟨E,s,P,four_or_five hi hx ht hP hL hR,hR⟩

end Septic.Motions
