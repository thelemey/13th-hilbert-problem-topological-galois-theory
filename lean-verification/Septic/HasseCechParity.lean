import Septic.HasseCechSymmetry
import Septic.HasseProjection
import Septic.FrobeniusBivectors

/-! Записка 55. §3. Явные проекторы на тривиальную и знаковую части H¹ под действием S₇. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

namespace Symmetry

variable {A : Charts k E} (R : Symmetry A) {x : A.Coh}

def even (x : A.Coh) := ∀ g : Perm Label, g.sign = 1 → R.onCoh g x = x

def alternating (x : A.Coh) := ∀ g : Perm Label, R.onCoh g x = (g.sign : k) • x

theorem odd_action (h : R.even x) (g : Perm Label) (hg : g.sign = -1) :
    R.onCoh g x = R.onCoh flip x := by
  have he : (flip⁻¹*g).sign = 1 := by rw [map_mul,map_inv,flip_sign,hg,inv_mul_cancel]
  have hh := R.coh_mul flip (flip⁻¹*g) x
  rwa [mul_inv_cancel_left,h _ he] at hh

theorem split [CharP k 17] (h : R.even x) :
    ∃ y z, R.fixed y ∧ R.alternating z ∧ x = y + z := by
  refine ⟨(2:k)⁻¹ • (x + R.onCoh flip x),(2:k)⁻¹ • (x - R.onCoh flip x),?_,?_,?_⟩
  · intro g
    rw [map_smul,map_add,← R.coh_mul]
    rcases Int.units_eq_one_or g.sign with hg|hg
    · rw [h _ hg,R.odd_action h _ (by rw [map_mul,hg,flip_sign,one_mul])]
    rw [R.odd_action h _ hg,h (g*flip) (by rw [map_mul,hg,flip_sign,neg_mul_neg,one_mul]),add_comm]
  · intro g
    rw [map_smul,map_sub,← R.coh_mul]
    rcases Int.units_eq_one_or g.sign with hg|hg
    · rw [h _ hg,R.odd_action h _ (by rw [map_mul,hg,flip_sign,one_mul]),hg]
      simp
    rw [R.odd_action h _ hg,h (g*flip) (by rw [map_mul,hg,flip_sign,neg_mul_neg,one_mul]),hg]
    simp [← smul_neg]
  rw [← smul_add,add_add_sub_cancel,← two_smul k,inv_smul_smul₀ (Frobenius.two_unit k)]

theorem even_add {y : A.Coh} (hx : R.fixed x) (hy : R.alternating y) : R.even (x+y) := by
  intro g hg
  rw [map_add,hx,hy,hg]
  simp

theorem disjoint [CharP k 17] {y : A.Coh} (hx : R.fixed x) (hy : R.alternating y)
    (he : x+y = 0) : x = 0 ∧ y = 0 := by
  have hh := congrArg (R.onCoh flip) he
  rw [map_add,hx,hy,flip_sign,map_zero] at hh
  have hh' : x = y := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh)
  subst y
  rw [← two_smul k] at he
  have hx0 := (smul_eq_zero.mp he).resolve_left (Frobenius.two_unit k)
  exact ⟨hx0,hx0⟩

end Symmetry


end Cech

end Septic.HasseWitt
