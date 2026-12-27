import Septic.TwoPoles
import Septic.CurveVelocities

/-! Записка 43, §2. Два независимых аргумента можно выбрать
в самой базе E. На кривой и этих аргументах определяется всякое
дифференцирование M над константами. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {F k E M : Type} [Field F] [Field k] [Field E] [Field M]

theorem trdeg_trans_simple [Algebra F M] {p : M} (hp : Transcendental F p) :
    Algebra.trdeg F F⟮p⟯ = 1 := by
  apply le_antisymm
  · have hh := trdeg_generators F ![p]
    have hr : Set.range ![p] = {p} := by ext z; simp [eq_comm]
    rw [hr] at hh
    simpa using hh
  · rw [Cardinal.one_le_iff_ne_zero]
    intro he
    letI := trdeg_eq_zero_iff.mp he
    exact hp ((Algebra.IsAlgebraic.isAlgebraic (R := F)
      (⟨p,mem_adjoin_simple_self F p⟩ : F⟮p⟯)).algHom F⟮p⟯.val)

theorem trdeg_step_external [Algebra F M] {p : M} (hp : Transcendental F p) :
    Algebra.trdeg F M = 1 + Algebra.trdeg F⟮p⟯ M := by
  rw [← trdeg_add_eq F F⟮p⟯,trdeg_trans_simple hp]

variable [Algebra k M] [CharZero k] [CharZero M] {D : IntermediateField k M}
    {p q : M} (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)

include hd hm in
omit [CharZero k] [CharZero M] in
theorem external_algebraic (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q) :
    Algebra.IsAlgebraic D⟮p⟯⟮q⟯ M := by
  apply trdeg_eq_zero_iff.mp
  by_contra hn
  have hh := Cardinal.one_le_iff_ne_zero.mpr hn
  rw [← trdeg_add_eq k D,hd,trdeg_step_external hp,trdeg_step_external hq] at hm
  have hl : (1 : Cardinal) + (1 + (1 + 1)) ≤ 3 :=
    (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hh))).trans hm.le
  norm_num at hl

include hd hm in
omit [CharZero M] in
theorem external_zero (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q)
    (d : Derivation k M M) (hz : ∀ a ∈ D, d a = 0) (h₁ : d p = 0) (h₂ : d q = 0) :
    d = 0 := by
  letI := external_algebraic hd hm hp hq
  have h (F : Type) [Field F] [CharZero F] [Algebra F M] (z : M)
      (hf : ∀ x : F, d (algebraMap F M x) = 0) (hh : d z = 0) :
      ∀ a : F⟮z⟯, d (a : M) = 0 := by
    intro a
    refine adjoin_induction F (p := fun y _ => d y = 0) ?_ hf ?_ ?_ ?_ a.property
    · rintro _ rfl
      exact hh
    · intro x y _ _ hx hy
      rw [map_add,hx,hy,add_zero]
    · intro x _ hx
      rw [d.leibniz_inv,hx,smul_zero]
    · intro x y _ _ hx hy
      rw [d.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
  have ha := h D p (fun x => hz x x.property) h₁
  have hb := h D⟮p⟯ q ha h₂
  exact Derivation.ext fun z => kills_algebraic d hb (Algebra.IsAlgebraic.isAlgebraic z)

end Septic
