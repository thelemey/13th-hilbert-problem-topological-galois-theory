import Septic.CostCoefficients

/-! Записка 60. §4. Поле коэффициентов после фиксации масштаба порождается не более чем k элементами. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}
variable {m : ℕ} {t : Fin (m+1) → Ω}

open Polynomial

theorem normalized_bound [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (hd : 0 < d) (hn : n = m + (d+1)) (h : Moments m x) (hx : ∀ i, x i ≠ 0)
    (hs : invSum x = 1) : Algebra.trdeg k (unorderedField k x) ≤ d := by
  let P := pointsPolynomial univ x
  let z (i : Fin d) := if i.val = 0 then P.coeff 0 else P.coeff (i.val+1)
  let L := generated k z
  have he : unorderedField k x ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change P.coeff i ∈ L
    have hg : P.natDegree = n := by simp [P,pointsPolynomial]
    have hm : P.Monic := monic_prod_X_sub_C x univ
    have hz : P.coeff 0 ∈ L := by
      have hh : z ⟨0,hd⟩ ∈ L := (inside k z ⟨0,hd⟩).property
      simpa only [z,if_pos rfl] using hh
    rcases lt_trichotomy i n with hl|rfl|hu
    · by_cases hi : d < i
      · have hh := h.coeff (j:=n-i) (by omega) (by omega) (by omega)
        rw [Nat.sub_sub_self hl.le] at hh
        exact (show P.coeff i = 0 from hh) ▸ (zero_mem L)
      obtain _|_|j := i
      · exact hz
      · have hh : P.coeff 1 = -P.coeff 0 := by rw [invSum_coeff hx,hs,neg_one_mul]
        rw [hh]
        exact neg_mem hz
      have hh : z ⟨j+1,by omega⟩ ∈ L := (inside k z ⟨j+1,by omega⟩).property
      simpa only [z,if_neg (Nat.succ_ne_zero j)] using hh
    · rw [← hg,hm.coeff_natDegree]
      exact one_mem _
    rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hu)]
    exact zero_mem _
  apply (trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans
  simpa using trdeg_generators k z

noncomputable def normalized (x : Fin n → Ω) (i : Fin n) : Ω := invSum x * x i

theorem normalized_injective (hi : Function.Injective x) (hs : invSum x ≠ 0) :
    Function.Injective (normalized x) :=
  fun _ _ he => hi (mul_left_cancel₀ hs he)

theorem normalized_trdeg [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (hd : 0 < d) (hn : n = m + (d+1)) (h : Moments m x) (hx : ∀ i, x i ≠ 0)
    (hs : invSum x ≠ 0) : Algebra.trdeg k (unorderedField k (normalized x)) ≤ d :=
  normalized_bound k hd hn (h.scale _) (fun i => mul_ne_zero hs (hx i))
    ((invSum_scale x _).trans (inv_mul_cancel₀ hs))

theorem normalized_action (σ : Ω →+* Ω) (e : Equiv.Perm (Fin n))
    (h : ∀ i, σ (x i) = x (e i)) (i) :
    σ (normalized x i) = normalized x (e i) := by
  simp only [normalized,invSum,map_mul,map_sum,map_inv₀,h]
  rw [Equiv.sum_comp e (fun j => (x j)⁻¹)]

end Septic.Cost
