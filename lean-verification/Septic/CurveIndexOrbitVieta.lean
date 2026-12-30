import Septic.CurveIndexOrbitIdeal
import Mathlib.RingTheory.Polynomial.Vieta

/-! Записка 04. §4. Пять коэффициентов конуса как элементарные симметрические многочлены. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {j d : ℕ} {I : Ideal (RootVars k)}

def chosen (j d : ℕ) := 0 < d ∧ d < 7 ∧ d ≠ 7-j

theorem rootCoeff_vieta (k : Type) [Field k] (hd : d ≤ 7) :
    rootCoeff k (7-d) = (-1)^d * esymm (Fin 7) k d := by
  let S := (univ : Finset (Fin 7)).val.map (fun i => (X i : RootVars k))
  have hc : S.card = 7 := by simp [S]
  have he := Multiset.prod_X_sub_C_coeff S (k:=7-d) (by omega)
  rw [hc,Nat.sub_sub_self hd] at he
  rw [esymm_eq_multiset_esymm]
  unfold S at he
  rw [Multiset.map_map] at he
  exact he

theorem sparse_esymm :
    sparseIdeal k j ≤ I ↔ ∀ d, chosen j d → esymm (Fin 7) k d ∈ I := by
  rw [sparseIdeal_le]
  have hu (i : ℕ) : IsUnit ((-1 : RootVars k)^i) := (isUnit_one.neg).pow _
  constructor
  · intro h d hd
    unfold chosen at hd
    have hh := h (7-d) (by unfold missing;omega)
    rwa [rootCoeff_vieta k (by omega),I.unit_mul_mem_iff_mem (hu d)] at hh
  intro h n hn
  unfold missing at hn
  have he := h (7-n) (by unfold chosen;omega)
  have hh := (I.unit_mul_mem_iff_mem (x:=esymm (Fin 7) k (7-n)) (hu (7-n))).mpr he
  rwa [← rootCoeff_vieta k (by omega),Nat.sub_sub_self (by omega : n ≤ 7)] at hh

end Septic.CurveIndex
