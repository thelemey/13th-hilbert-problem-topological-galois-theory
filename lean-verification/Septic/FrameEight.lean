import Septic.ThreeQuadratics
import Septic.ScaleConjugates
import Septic.FixedFrameParameter

/-! Записка 50. Последний участок формулы (2). Три явных квадратичных шага от J до матрицы B. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable [CharZero k] [CharZero M] [IsAlgClosed M]

theorem frame_steps (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ K)
    (he : GraphEq x y B.a B.b B.c B.e) (h : RightChoice k (squared y) t d r)
    (hy : Function.Injective (squared y)) (hr : 3 ≤ crossRank k (squared y)) :
    ThreeQuadratics (coordinates K (branchQuad B)) (coordinates K (entries B)) := by
  obtain ⟨i,hi⟩ := branch_nonzero B
  let J := coordinates K (branchQuad B)
  let F := coordinates K (entries B)
  let m := marking B i
  let v := rowRatio B
  let U := enlarge J m
  let V := enlarge U (v^2)
  let W := enlarge V v
  have hl : J ≤ U := le_enlarge _ _
  have hn : U ≤ V := le_enlarge _ _
  have hp : V ≤ W := le_enlarge _ _
  have hm : m ∈ U := mem_enlarge _ _
  have hu : U ≤ F := enlarge_le (critical_le K B) (marking_mem K B i)
  have hv : v ∈ F := row_mem K B
  have hs : StableSet U x := roots_stable hx (hk.trans ((base_coordinates K _).trans hl))
  have hq : QuadraticOver U (v^2) := two_conjugates
    (scale_conjugates (B := B) hl hi hm hs he h hy hr)
  refine ⟨m,v^2,v,square_over (marking_square K B i),hq,
    square_over (mem_enlarge U (v^2)),le_antisymm ?_ ?_⟩
  · exact enlarge_le (enlarge_le hu (pow_mem hv 2)) hv
  · exact frame_recovered (hl.trans (hn.trans hp)) hi (hp (hn hm)) (mem_enlarge V v)

theorem frame_eight (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ K)
    (he : GraphEq x y B.a B.b B.c B.e) (h : RightChoice k (squared y) t d r)
    (hy : Function.Injective (squared y)) (hr : 3 ≤ crossRank k (squared y)) :
    let F₁ := coordinates K (branchQuad B)
    let F₀ := enlarge (coordinates K (entries B)) d
    F₀ = coordinates K (entries B) ∧ ThreeQuadratics F₁ F₀ ∧ extensionDegree F₁ F₀ ∣ 8 := by
  have hh := fixed_frame_parameter (B := B) hx hk he h hy hr
  have hq := frame_steps (B := B) hx hk he h hy hr
  intro F₁ F₀
  have hu : F₀ = coordinates K (entries B) :=
    le_antisymm (enlarge_le le_rfl hh) (le_enlarge _ _)
  rw [hu]
  exact ⟨rfl,hq,hq.divides⟩

end Septic.Descent
