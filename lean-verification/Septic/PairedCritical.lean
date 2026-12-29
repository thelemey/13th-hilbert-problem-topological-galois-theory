import Septic.PairedSupport

/-! Записка 51. Каждое неупорядоченное разбиение определяет одну критическую пару. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}

theorem RegularFour.square_ne (h : RegularFour s) : s^2 ≠ 1 := by
  intro he
  have hh : (s-1)*(s- -1) = 0 := by linear_combination he
  exact mul_ne_zero (sub_ne_zero.mpr h.ne) (sub_ne_zero.mpr h.neg) hh

theorem paired_axes [CharZero F] (h : RegularFour s) (he : pairing B s = pairing G t) :
    Axes (transition G B) := by
  let T := transition G B
  have hu : T.a*T.c*1^2 = T.b*T.e ∧ T.a*T.c*s^2 = T.b*T.e := by
    unfold pairing at he
    rcases pair_exchange he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact ⟨duo_odd h₁,duo_odd h₂⟩
  have ha : T.a*T.c = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h.square_ne)
    linear_combination hu.2 - hu.1
  have hb : T.b*T.e = 0 := by rw [← hu.1,ha,zero_mul]
  rcases mul_eq_zero.mp ha with h'|h'
  · have hn : T.b ≠ 0 := fun hh => T.det (by rw [h',hh];ring)
    exact .inr ⟨h',(mul_eq_zero.mp hb).resolve_left hn⟩
  have hn : T.e ≠ 0 := fun hh => T.det (by rw [h',hh];ring)
  exact .inl ⟨(mul_eq_zero.mp hb).resolve_right hn,h'⟩

def projectiveData {ι : Type} (x : ι → F) : ι × ι → F := fun ij => x ij.1/x ij.2

def criticalData (B : Frame F) := projectiveData (branchQuad B)

theorem data_scale {ι : Type} {x y : ι → F} (hl : r ≠ 0) (he : ∀ i, x i = r*y i) :
    projectiveData x = projectiveData y := by
  funext i
  simp only [projectiveData,he,mul_div_mul_left _ _ hl]

theorem paired_critical [CharZero F] (h : RegularFour s) (he : pairing B s = pairing G t) :
    criticalData B = criticalData G := by
  obtain ⟨_,hl,hh⟩ := axes_same (paired_axes h he)
  exact (data_scale hl hh).symm

end Septic.Parameters
