import Septic.CriticalEquiv

/-! Записка 50. Маркировка критической пары нормированным определителем матрицы. -/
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

def detB (B : Frame M) := B.a*B.e-B.b*B.c

def marking (B : Frame M) (i : Fin 3) := detB B / branchQuad B i

theorem branch_nonzero (B : Frame M) : ∃ i, branchQuad B i ≠ 0 := by
  by_contra! h
  have he : (detB B)^2 = branchQuad B 1 ^ 2 - 4*branchQuad B 0*branchQuad B 2 := by
    simp [detB,branchQuad]
    ring
  exact pow_ne_zero 2 B.det (by simpa [h] using he)

theorem marking_square (K : IntermediateField k M) (B : Frame M) (i : Fin 3) :
    marking B i ^ 2 ∈ coordinates K (branchQuad B) := by
  have he : (detB B)^2 = branchQuad B 1 ^ 2 - 4*branchQuad B 0*branchQuad B 2 := by
    simp [detB,branchQuad]
    ring
  have hh : marking B i ^ 2 = (branchQuad B 1 / branchQuad B i)^2 -
      4*(branchQuad B 0 / branchQuad B i)*(branchQuad B 2 / branchQuad B i) := by
    rw [marking,div_pow,he]
    simp only [div_eq_mul_inv]
    ring
  rw [hh]
  let F := coordinates K (branchQuad B)
  have h₄ : (4 : M) ∈ F := by exact_mod_cast F.natCast_mem 4
  exact F.sub_mem (pow_mem (ratio_mem K _ _ _) 2)
    (F.mul_mem (F.mul_mem h₄ (ratio_mem K _ _ _)) (ratio_mem K _ _ _))

theorem marking_mem [CharZero M] [IsAlgClosed M] (K : IntermediateField k M)
    (B : Frame M) (i : Fin 3) : marking B i ∈ coordinates K (entries B) := by
  apply fixed_over
  intro σ
  obtain ⟨l,hl,ha,hb,hc,he⟩ := entries_scale (K := K) (B := B) σ le_rfl
  have hd : σ (detB B) = l^2 * detB B := by simp [detB,ha,hb,hc,he];ring
  have hh : σ (branchQuad B i) = l^2 * branchQuad B i := by
    fin_cases i <;> simp [branchQuad,ha,hb,hc,he] <;> ring
  rw [marking,map_div₀,hd,hh,mul_div_mul_left _ _ (pow_ne_zero _ hl)]

theorem axes_marked [CharZero M] {i : Fin 3} (hi : branchQuad B i ≠ 0)
    (hs : SameCritical G B) (hm : marking G i = marking B i) :
    (transition G B).b = 0 ∧ (transition G B).c = 0 := by
  rcases same_axes hs with hh|⟨ha,_⟩
  · exact hh
  obtain ⟨l,hl,hq⟩ := hs
  have hd : detB G = l*detB B := by
    rw [marking,marking,hq,div_eq_div_iff (mul_ne_zero hl hi) hi] at hm
    apply mul_right_cancel₀ hi
    linear_combination hm
  have h₀ := hq 0
  have h₁ := hq 1
  have h₂ := hq 2
  simp [branchQuad] at h₀ h₁ h₂
  simp only [transition] at ha
  exfalso
  apply mul_ne_zero (mul_ne_zero (two_ne_zero : (2:M) ≠ 0) hl) (pow_ne_zero 2 B.det)
  unfold detB at hd
  linear_combination 2*(G.e*B.a-G.c*B.b)*ha - (B.a*B.e-B.b*B.c)*hd -
    (B.a*B.e+B.b*B.c)*h₁ + 2*B.b*B.e*h₀ + 2*B.a*B.c*h₂

end Septic.Descent
