import Septic.QuarticMotionSetting
import Septic.QuarticMotionTheoremOne

/-! Записка 62. §§1,4. Теорема 1 для исходных данных, без отдельно заданного направления. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}
variable [CharZero M]
variable (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
include s hu hv hw

theorem Setting.rank_two (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) :
    affRank k (values x (quartic u v w)) 0 1 = 2 ∧
    ∃ D : Derivation k M M, D ≠ 0 ∧ ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0 := by
  have hj := (s.outputs hu hv hw).2.ne (by decide : (1:Label) ≠ 0)
  obtain ⟨hl,hh⟩ := rank_iff s.family s.labels (quartic_degree ..) hj
  obtain ⟨D,hd,h⟩ := hh.mp (hl.mp hr)
  exact ⟨hl.mp hr,D,hd,h.ratios 0 1⟩

variable [IsAlgClosed k]
theorem Setting.recover (hd : D ≠ 0)
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0) :
    let K := orientedBase k a b z x
    let p := parameters (septic a b z) 3
    (∃ e, D (p e) ≠ 0) ∧
    (∀ e, D (p e) ≠ 0 → directionField K D a b z e = K ⊔ adjoin k {u,v,w}) ∧
    (∀ d : Derivation k M M, Flat d (values x (quartic u v w)) → ∃ t : M, d = t • D) ∧
    ∀ u' v' w', Flat D (values x (quartic u' v' w')) → u' = u ∧ v' = v ∧ w' = w := by
  have hy := (s.outputs hu hv hw).2
  have hj := hy.ne (by decide : (1:Label) ≠ 0)
  have hc (i : Fin 3) : ![a,b,z] i ∈ orientedBase k a b z x :=
    coeff_le_oriented k a b z x (subset_adjoin k _ (Set.mem_range_self i))
  refine ⟨pivot s.family hd,fun e he => ?_,fun d h => ?_,fun _ _ _ h => ?_⟩
  · exact theorem_one s.family s.labels hy hs (hc 0) (hc 1) (hc 2) he
  · exact same_direction s.family s.labels (quartic_degree ..) hj hd (flat_of_ratios hj hs) h
  exact unique_quartic s.family s.labels hd hy hs h

end Septic.QuarticMotion
