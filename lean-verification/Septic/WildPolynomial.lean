import Septic.WildGalois
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.Finite.Basic

/-! Записка 56. §3. Многочлен одного шага и все его корни в характеристике 17. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField
open scoped Classical IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {b : K} {z : L}
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def stepPoly {R : Type} [CommRing R] (b : R) : R[X] := X^17 - X - C b

theorem step_degree (b : K) : (stepPoly b).natDegree = 17 := by
  unfold stepPoly
  compute_degree!

theorem step_monic (b : K) : (stepPoly b).Monic := by
  rw [Monic,leadingCoeff,step_degree]
  simp [stepPoly,coeff_X_pow,coeff_X]

theorem step_map {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) (x : R) :
    (stepPoly x).map j = stepPoly (j x) := by simp [stepPoly]

theorem step_eval (z : L) (b : K) :
    aeval z (stepPoly b) = 0 ↔ z^17 - z = algebraMap K L b := by
  simp only [stepPoly,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]

theorem step_integral (hz : z^17-z = algebraMap K L b) : IsIntegral K z :=
  ⟨stepPoly b,step_monic _,(step_eval _ _).mpr hz⟩

variable [CharP L 17]

theorem step_separable (b : L) : (stepPoly b).Separable := by
  change IsCoprime _ (derivative _)
  have he : (17:L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 17
  simp only [stepPoly,derivative_sub,derivative_X_pow,derivative_X,derivative_C,
    Nat.cast_ofNat,he,map_zero,zero_mul,zero_sub,sub_zero]
  exact ⟨0,-1,by simp⟩

def prime (L : Type) [Field L] [CharP L 17] : ZMod 17 →+* L := ZMod.castHom (dvd_refl 17) L

theorem prime_val (i : ZMod 17) : prime L i = (i.val:L) := by
  exact (congrArg (prime L) (ZMod.natCast_zmod_val i).symm).trans (map_natCast _ _)

theorem step_translate (z : L) (i : ZMod 17) :
    (z + prime L i)^17 - (z + prime L i) = z^17 - z := by
  rw [add_pow_char,← map_pow,ZMod.pow_card]
  ring

theorem step_product (z : L) :
    stepPoly (z^17-z) = ∏ i : ZMod 17, (X-C (z+prime L i)) := by
  symm
  let y (i : ZMod 17) := z + prime L i
  have hi : Function.Injective y := fun _ _ he => (prime L).injective (add_left_cancel he)
  let q := ∏ i, (X-C (y i))
  have hd : q.natDegree = 17 := by simp [q,ZMod.card]
  have hl : q.coeff 17 = 1 := by
    rw [← hd,coeff_natDegree]
    exact (monic_prod_X_sub_C y univ).leadingCoeff
  let b := z^17-z
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    have hh : (stepPoly b).eval (y i) = 0 := by simp [stepPoly,y,step_translate,b]
    rw [eval_sub,hh,sub_zero,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp [y])
  rw [ZMod.card]
  refine Nat.lt_of_le_of_lt ?_ (by decide : 16 < 17)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change (q - stepPoly b).coeff n = _
  rw [coeff_sub]
  by_cases he : n = 17
  · subst n
    rw [hl,← step_degree b,coeff_natDegree,(step_monic b).leadingCoeff,sub_self]
  have hm := step_degree b
  rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n),
    coeff_eq_zero_of_natDegree_lt (by omega : (stepPoly b).natDegree < n),sub_zero]

end Septic.Wild
