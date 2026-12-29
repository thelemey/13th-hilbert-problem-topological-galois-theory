import Septic.PointedOutside
import Septic.PencilEight

/-! Записка 49, §6. Применение вычисления на квартике к пучку
записки 47. Сечение берём из второго образующего W. -/
namespace Septic.Diagram
open WeierstrassCurve Affine Polynomial IntermediateField Pointed PencilNorm
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {a b c : M} {x t : Label → M} {U W : Form M} {z : Row M}

def RegularPencil.points (h : RegularPencil x t U W z) (hx : RootLabels a b c x)
    (i : Fin 3) (m : Label) : (pointed (centered U W z i)).toAffine.Point :=
  Point.some ((h.marked hx i).2.2.2.1 m)

def RegularPencil.reflectionPoint (h : RegularPencil x t U W z) (hx : RootLabels a b c x)
    (i : Fin 3) : (pointed (centered U W z i)).toAffine.Point :=
  letI := h.centered_elliptic i
  mate (h.origin_data hx i).1 (h.origin_data hx i).2

omit [CharZero M] in
theorem shift_degree (f : M[X]) (r : M) :
    (f.comp (C r+X)).natDegree ≤ f.natDegree := by
  rw [natDegree_comp]
  have hh : (C r + X).natDegree ≤ 1 := by compute_degree!
  exact (Nat.mul_le_mul_left _ hh).trans (mul_one _).le

set_option maxHeartbeats 600000 in
theorem RegularPencil.sum [IsAlgClosed M] (h : RegularPencil x t U W z)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    {B : IntermediateField k M} (i : Fin 3)
    (hb : ∀ j, centered U W z i j ∈ B) (ho : ∀ m, x m - residualX U W ∉ B)
    (hm : (4:ℕ) • h.reflectionPoint hx i ≠ 0) :
    ∑ m, h.points hx i m = (4:ℕ) • h.reflectionPoint hx i := by
  let A := member U W (z i)
  let r := residualX U W
  let Q := centered U W z i
  let q := ordinate U W z i
  let P := (evenPoly A W).comp (C r+X)
  let L := (oddPoly A W).comp (C r+X)
  let u := fun m => x m-r
  let v := fun m => alongT A (x m) (t m)
  letI : (pointed Q).IsElliptic := h.centered_elliptic i
  have hx' (m) : u m ≠ 0 := (h.seven_data i m).1
  have hv (m) : (v m)^2 = quarticAt Q (u m) := (h.seven_data i m).2
  have hu : Function.Injective u := fun _ _ he => hx.inj (sub_left_inj.mp he)
  have hq : q^2 = Q 0 := (h.origin_data hx i).1
  have hn : q ≠ 0 := (h.origin_data hx i).2
  have hp : P.natDegree ≤ 4 := (shift_degree _ r).trans (degrees A W).1
  have hl : L.natDegree ≤ 2 := (shift_degree _ r).trans (degrees A W).2
  obtain ⟨h₀,h₁⟩ := section_zero h hx i
  have he : P.eval 0 + q*L.eval 0 = 0 := by
    simpa only [P,L,eval_comp,eval_add,eval_X,eval_C,add_zero] using h₀
  have hg : L.eval 0 ≠ 0 := by
    rw [show L.eval 0 = (oddPoly A W).eval r by simp [L]]
    exact (eight_transverse hi h hx i (marked_on_section h hx i).1).2
  have hs (m) : P.eval (u m)+v m*L.eval (u m) = 0 := by
    simp only [P,L,u,eval_comp,eval_add,eval_X,eval_C,add_sub_cancel]
    exact h₁ m
  exact sum_from_section hq hn hu hx' hv hm
    (fun m => sheet_outside hq hn (hx' m) (hv m) hb (ho m)) hp hl he hg hs

end Septic.Diagram
