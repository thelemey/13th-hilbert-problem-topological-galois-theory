import Septic.SecondSlope
import Septic.MarkedOrbit

/-! Записка 49, §6. Критерий для второй проекции по координатам
в карте восьмой точки. Разобраны оба случая ветвления. -/
namespace Septic.Diagram.Patch
open WeierstrassCurve Affine IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {B : IntermediateField k M}
    {p : Patch M} {x t X Y : Label → M} {s : M}

structure Over (B : IntermediateField k M) (p : Patch M) : Prop where
  a : p.a ∈ B
  b : p.b ∈ B
  c : p.c ∈ B
  d : p.d ∈ B
  e : p.e ∈ B
  h : p.h ∈ B

theorem Over.center (h : p.Over B) : p.centerX (-p.c/p.a) ∈ B := by
  let v := -p.c/p.a
  have hv : v ∈ B := B.div_mem (B.neg_mem h.c) h.a
  rw [centerX,sq,sq]
  exact B.add_mem (B.add_mem
    (B.mul_mem (B.mul_mem (by norm_num) (B.mul_mem h.b h.b)) (B.mul_mem hv hv))
    (B.mul_mem (B.sub_mem (B.mul_mem (B.mul_mem (by norm_num) h.b) h.d)
      (B.mul_mem (B.mul_mem (by norm_num) h.a) h.e)) hv))
    (B.mul_mem (B.mul_mem (by norm_num) h.b) h.h)

theorem projection [CharZero M] [IsAlgClosed M] [(pointed p.branch).IsElliptic]
    (hp : ∀ i, (pointed p.branch).toAffine.Nonsingular (X i) (Y i))
    (hg : ∀ i, p.ChartPoint (x i) (t i-s) (X i) (Y i))
    (ho : Cubic.Orbit B X) (hB : p.Over B) (hQ : ∀ i, p.branch i ∈ B) (hb : p.b ≠ 0) :
    Cubic.Shifted (fun i => Point.some (hp i)) t := by
  by_cases ha : p.a = 0
  · have hh (i) := (hg i).ramified ha
    have hn : -4*p.b*p.c ≠ 0 := by
      intro hn
      have hm (i) : X i + 2*p.b*p.h = 0 :=
        (mul_eq_zero.mp ((hh i).trans hn)).resolve_left (hg i).y_ne
      exact ho.inj.ne (show (0:Label) ≠ 1 by decide)
        (add_right_cancel ((hm 0).trans (hm 1).symm))
    exact ⟨0,X,inverse_pair hn hh,fun i => by
      change Quarter.axis (Point.some (hp i)-0) = _
      rw [sub_zero]; rfl⟩
  let v := -p.c/p.a
  have hc : p.c = -p.a*v := by unfold v; field_simp
  let m (i) := (-2*p.a)/(t i-s)-p.offset v
  have hm (i) : (t i-s)*(m i+p.offset v) = -2*p.a := by
    unfold m
    rw [sub_add_cancel,mul_div_cancel₀ _ (hg i).y_ne]
  have hr := inverse_pair (mul_ne_zero (show (-2:M) ≠ 0 by norm_num) ha) hm
  obtain ⟨h₂,h₄,h₆⟩ := pointed_over hQ
  refine ho.shifted rfl rfl (center_on hc) hB.center h₂ h₄ h₆ hp hr ?_
  intro i
  apply mul_left_cancel₀ (hg i).y_ne
  linear_combination (X i-p.centerX v)*(hm i) + (hg i).line hb hc

end Septic.Diagram.Patch
