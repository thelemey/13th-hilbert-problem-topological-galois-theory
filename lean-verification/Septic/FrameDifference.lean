import Septic.CoordinateField
import Septic.SquareAxes

/-! Записка 50. Две матрицы имеют одну критическую пару тогда и только тогда, когда их отношение сохраняет оси. -/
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

def transition (G B : Frame M) : Frame M :=
  ⟨G.a*B.e-G.b*B.c, G.b*B.a-G.a*B.b,
   G.c*B.e-G.e*B.c, G.e*B.a-G.c*B.b, by
    convert mul_ne_zero G.det B.det using 1
    ring⟩

theorem transition_graph (h : GraphEq x y B.a B.b B.c B.e)
    (g : GraphEq x z G.a G.b G.c G.e) :
    let T := transition G B
    GraphEq y z T.a T.b T.c T.e := by
  intro T i
  simp only [T,transition]
  linear_combination (B.a-B.c*y i)*g i + (G.c*z i-G.a)*h i

def Axes (T : Frame M) : Prop := (T.b = 0 ∧ T.c = 0) ∨ (T.a = 0 ∧ T.e = 0)

def SameCritical (G B : Frame M) : Prop :=
  ∃ l : M, l ≠ 0 ∧ ∀ i, branchQuad G i = l * branchQuad B i

theorem same_axes (h : SameCritical G B) : Axes (transition G B) := by
  obtain ⟨l,_,hh⟩ := h
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  simp [branchQuad] at h₀ h₁ h₂
  let T := transition G B
  have ha : T.a*T.c = 0 := by
    simp only [T,transition]
    linear_combination B.e^2*h₀ - B.e*B.c*h₁ + B.c^2*h₂
  have hb : T.b*T.e = 0 := by
    simp only [T,transition]
    linear_combination B.b^2*h₀ - B.b*B.a*h₁ + B.a^2*h₂
  rcases mul_eq_zero.mp ha with h|h
  · have hn : T.b ≠ 0 := fun he => T.det (by rw [h,he];ring)
    exact .inr ⟨h,(mul_eq_zero.mp hb).resolve_left hn⟩
  have hn : T.e ≠ 0 := fun he => T.det (by rw [h,he];ring)
  exact .inl ⟨(mul_eq_zero.mp hb).resolve_right hn,h⟩

theorem axes_same (h : Axes (transition G B)) : SameCritical G B := by
  let T := transition G B
  let d := B.a*B.e-B.b*B.c
  let l := T.a*T.e+T.b*T.c
  have hn : l ≠ 0 := by
    have hh := T.det
    change Axes T at h
    unfold l
    rcases h with ⟨hb,hc⟩|⟨ha,he⟩
    · simpa [hb,hc] using hh
    · simpa [ha,he] using hh
  have ht : T.a*T.c = 0 ∧ T.b*T.e = 0 := by
    change Axes T at h
    rcases h with ⟨hb,hc⟩|⟨ha,he⟩
    · simp [hb,hc]
    · simp [ha,he]
  refine ⟨l/d^2,div_ne_zero hn (pow_ne_zero _ B.det),fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ B.det)]
  obtain ⟨hp,hq⟩ := ht
  simp only [l,T,transition] at hp hq ⊢
  fin_cases i <;> simp [branchQuad]
  · linear_combination B.a^2*hp + B.c^2*hq
  · linear_combination 2*B.a*B.b*hp + 2*B.c*B.e*hq
  · linear_combination B.b^2*hp + B.e^2*hq

end Septic.Descent
