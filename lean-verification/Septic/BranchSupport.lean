import Septic.LineRoot

/-! Записка 51. Четыре простых прообраза ±1 и ±s под дробно-линейной заменой. -/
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

def slope (B : Frame F) (t : F) := B.a-t*B.c
def offset (B : Frame F) (t : F) := B.b-t*B.e

noncomputable def pre (B : Frame F) (t : F) := rootOf (slope B t) (offset B t)
noncomputable def factor (B : Frame F) (t : F) (x : M) :=
  linearValue (slope B t) (offset B t) x

theorem pre_det (B : Frame F) (u t : F) :
    slope B u*offset B t - offset B u*slope B t = (u-t)*(B.a*B.e-B.b*B.c) := by
  unfold slope offset
  ring

theorem pre_injective (B : Frame F) : Function.Injective (pre B) := by
  intro t u he
  by_contra hn
  exact distinct_roots ((pre_det B t u).trans_ne (mul_ne_zero (sub_ne_zero.mpr hn) B.det)) he

theorem factor_nonzero (B : Frame F) (t : F) (hx : Transcendental F x) :
    factor B t x ≠ 0 := by
  apply linear_nonzero hx
  by_contra! h
  apply B.det
  unfold slope offset at h
  rw [sub_eq_zero.mp h.1,sub_eq_zero.mp h.2]
  ring

noncomputable def supportFour (B : Frame F) (s : F) : Finset (Option F) :=
  {pre B 1,pre B (-1),pre B s,pre B (-s)}

structure RegularFour (s : F) : Prop where
  nz : s ≠ 0
  ne : s ≠ 1
  neg : s ≠ -1

theorem RegularFour.card [CharZero F] (h : RegularFour s) (B : Frame F) :
    (supportFour B s).card = 4 := by
  have hh (t u : F) : pre B t = pre B u ↔ t = u := (pre_injective B).eq_iff
  have he : s ≠ -s := fun h' => h.nz (by
    have hu : 2*s = 0 := by linear_combination h'
    exact (mul_eq_zero.mp hu).resolve_left two_ne_zero)
  have hn : (1:F) ≠ -1 := by norm_num
  have h₁ : (1:F) ≠ -s := fun hu => h.neg (by linear_combination hu)
  have h₂ : (-1:F) ≠ -s := fun hu => h.ne (by linear_combination hu)
  simp [supportFour,hh,hn,h₁,h₂,he,h.ne.symm,h.neg.symm]

end Septic.Parameters
