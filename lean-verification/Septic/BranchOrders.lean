import Septic.BranchSupport
import Septic.OddFibers

/-! Записка 51. Порядки нормированной дроби и чётность в полном прообразе четвёрки. -/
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

theorem odd_iff (hv : CurvePlace F v) (hx : Transcendental F x) :
    OddAt x S v ↔ ¬ 2 ∣ ∑ a ∈ S, (mult x a v : ℤ) := by
  constructor
  · rintro ⟨a,ha,hm⟩ hh
    have hz (b) (_ : b ∈ S) (he : b ≠ a) : (mult x b v : ℤ) = 0 := by
      have hh' : ¬ 0 < mult x b v := fun hb => he (mult_unique hv hx hb (odd_positive hm))
      omega
    rw [sum_eq_single_of_mem a ha hz] at hh
    omega
  intro hn
  by_contra he
  apply hn
  apply dvd_sum
  intro a ha
  have hh : 2 ∣ mult x a v := Classical.byContradiction fun h => he ⟨a,ha,h⟩
  omega

noncomputable def branchVal (B : Frame F) (s : F) (x : M) : M :=
  algebraMap F M (s^2)*(factor B 1 x * factor B (-1) x)/(factor B s x * factor B (-s) x)

theorem RegularFour.nonzero (h : RegularFour s) (B : Frame F) (hx : Transcendental F x) :
    branchVal B s x ≠ 0 :=
  div_ne_zero (mul_ne_zero ((map_ne_zero_iff _ (algebraMap F M).injective).mpr
    (pow_ne_zero _ h.nz)) (mul_ne_zero (factor_nonzero _ _ hx) (factor_nonzero _ _ hx)))
    (mul_ne_zero (factor_nonzero _ _ hx) (factor_nonzero _ _ hx))

theorem RegularFour.sum_support [CharZero F] (h : RegularFour s) (B : Frame F)
    (f : Option F → ℤ) : ∑ a ∈ supportFour B s, f a =
    f (pre B 1) + (f (pre B (-1)) + (f (pre B s) + f (pre B (-s)))) := by
  have hh (t u : F) : pre B t = pre B u ↔ t = u := (pre_injective B).eq_iff
  have he : s ≠ -s := fun h' => h.nz (by
    have hu : 2*s = 0 := by linear_combination h'
    exact (mul_eq_zero.mp hu).resolve_left two_ne_zero)
  have hn : (1:F) ≠ -1 := by norm_num
  have h₁ : (1:F) ≠ -s := fun hu => h.neg (by linear_combination hu)
  have h₂ : (-1:F) ≠ -s := fun hu => h.ne (by linear_combination hu)
  simp [supportFour,hh,hn,h₁,h₂,he,h.ne.symm,h.neg.symm]

theorem RegularFour.odd [CharZero F] (h : RegularFour s) (B : Frame F)
    (hv : CurvePlace F v) (hx : Transcendental F x) :
    OddAt x (supportFour B s) v ↔ ¬ 2 ∣ placeOrder v (branchVal B s x) := by
  have hn := (map_ne_zero_iff _ (algebraMap F M).injective).mpr (pow_ne_zero 2 h.nz)
  have he (t : F) := factor_nonzero B t hx
  have hu (t : F) : placeOrder v (factor B t x) =
      (mult x (pre B t) v : ℤ) - poleOrder v x := linear_order hv hx _ _
  rw [odd_iff hv hx,h.sum_support,branchVal,
    order_div _ (mul_ne_zero hn (mul_ne_zero (he _) (he _))) (mul_ne_zero (he _) (he _)),
    order_mul _ hn (mul_ne_zero (he _) (he _)),hv.constant_order,
    order_mul _ (he _) (he _),order_mul _ (he _) (he _)]
  simp only [hu]
  omega

end Septic.Parameters
