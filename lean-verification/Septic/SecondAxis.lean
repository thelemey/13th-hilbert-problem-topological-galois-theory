import Septic.PatchProjection

/-! Записка 49, §6. Вторая стрелка в тех же координатах на кубике,
что и первая. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {B : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

theorem Patch.origin_over {A : Form M} {r s : M} (hA : ∀ i j, A i j ∈ B)
    (hr : r ∈ B) (hs : s ∈ B) : (Patch.atOrigin A r s).Over B := by
  have hq (u : Row M) (hu : ∀ i, u i ∈ B) (v) (hv : v ∈ B) : quad u v ∈ B := by
    rw [quad,sq]
    exact B.add_mem (B.add_mem (hu 0) (B.mul_mem (hu 1) hv))
      (B.mul_mem (hu 2) (B.mul_mem hv hv))
  have hi (j) : columnD A r j ∈ B :=
    B.add_mem (hA 1 j) (B.mul_mem (B.mul_mem (by norm_num) hr) (hA 2 j))
  have hu (j) : specialize A r j ∈ B := hq _ (fun i => hA i j) _ hr
  refine ⟨?_,B.add_mem (hu 1) (B.mul_mem (B.mul_mem (by norm_num) hs) (hu 2)),
    hq _ (hA 2) _ hs,B.add_mem (hi 1) (B.mul_mem (B.mul_mem (by norm_num) hs) (hi 2)),
    hu 2,B.add_mem (hA 2 1) (B.mul_mem (B.mul_mem (by norm_num) hs) (hA 2 2))⟩
  change alongX A r s ∈ B
  rw [alongX_eq]
  exact hq _ hi _ hs

variable [CharZero M] [IsAlgClosed M]

theorem Patch.project_chart {p : Patch M} {Q : Quartic M} {X Y : Label → M} {s : M}
    [(pointed Q).IsElliptic] (he : p.branch = Q)
    (hp : ∀ i, (pointed Q).toAffine.Nonsingular (X i) (Y i))
    (hg : ∀ i, p.ChartPoint (x i) (t i-s) (X i) (Y i))
    (ho : Cubic.Orbit B X) (hB : p.Over B) (hQ : ∀ i, Q i ∈ B) (hb : p.b ≠ 0) :
    Cubic.Shifted (fun i => Point.some (hp i)) t := by
  subst Q
  exact Patch.projection hp hg ho hB hQ hb

theorem RegularPencil.second_axis (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (n : Fin 3)
    (ho : Cubic.Orbit B (fun m => (markedSeven U W z n x t m).1))
    (hQ : ∀ i, centered U W z n i ∈ B) (hr : residualX U W ∈ B) (hs : residualY U W ∈ B)
    (hA : ∀ i j, member U W (z n) i j ∈ B) (ht : ∀ i, t i ≠ residualY U W) :
    Cubic.Shifted (h.points hx n) t := by
  let A := member U W (z n)
  let r := residualX U W
  let s := residualY U W
  let p := Patch.atOrigin A r s
  let X := fun m => (markedSeven U W z n x t m).1
  let Y := fun m => (markedSeven U W z n x t m).2
  obtain ⟨hU,hW⟩ := residual_pair hx h.left h.right h.resultant h.minor
  have hO : atPair A r s = 0 := by
    unfold A r s
    rw [atPair_member,hU,hW]; ring
  have he : p.branch = centered U W z n := Patch.branch_at hO
  letI := h.centered_elliptic n
  have hb : p.b ≠ 0 := (h.origin_data hx n).2
  refine Patch.project_chart (x := fun i => x i-r) (s := s) he
    (h.marked hx n).2.2.2.1 ?_ ho (Patch.origin_over hA hr hs) hQ hb
  intro i
  have h₁ : x i-r ≠ 0 := (h.seven_data n i).1
  have h₂ : p.ord (x i-r) (t i-s) = alongT A (x i) (t i) := Patch.ord_at _ _ _ _ _
  refine Patch.chart_point h₁ (sub_ne_zero.mpr (ht i)) ?_ ?_ ?_
  · rw [Patch.eqn_at,hO,sub_zero]
    unfold A
    rw [atPair_member,h.left.points,h.right.points]
    ring
  · rw [he,h₂]
    exact (h.seven_data n i).2
  · rw [he,h₂]
    exact graph_image _ (h.origin_data hx n).2 h₁ _

end Septic.Diagram
