import Septic.CurveIndexPencilModel
import Septic.NinetyLabels

/-! Записка 04. §4. Построение поля меток над произвольными константами. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

theorem pencil_factor (hj : j < 7) (hi : Function.Injective z)
    (hz : ∀ i, OnPencil j s (z i)) :
    sevenPolynomial z = pencil j s := by
  apply sub_eq_zero.mp
  apply vanishes_at_seven hi
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases h : n = 7
    · subst n
      have hh := (pencil_monic hj s).coeff_natDegree
      rw [pencil_degree hj] at hh
      rw [seven_leading,hh,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [seven_degree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [pencil_degree hj]; omega),sub_zero]
  intro i
  have he : aeval (z i) (pencil j s) = 0 := (pencil_root.mpr (hz i))
  rw [map_sub,he,sub_zero,sevenPolynomial,pointsPolynomial,map_prod]
  exact prod_eq_zero (mem_univ i) (by rw [map_sub,aeval_X,aeval_C]; simp)

variable [CharZero M] [IsAlgClosed M]

theorem pencil_separable (hj : j = 1 ∨ j = 2) (ht : Transcendental k s) :
    (pencil j s).Separable := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed M M _ _).mpr
  intro t
  apply or_iff_not_imp_left.mpr
  intro h
  have hn : s ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  intro hd
  have he : 1 < (pencil j s).rootMultiplicity t := (one_lt_rootMultiplicity_iff_isRoot
    (pencil_monic (j:=j) (by omega) s).ne_zero).mpr ⟨not_not.mp h,hd⟩
  exact not_critical hj ht (pencil_only_double hj hn he).2

theorem construct_pencil (hj : j = 1 ∨ j = 2) (ht : Transcendental k s) :
    ∃ (L : IntermediateField k M) (t : L) (u : Label → L), (t : M) = s ∧ PencilModel k j t u := by
  have hl : j < 7 := by omega
  let p := pencil j s
  have hc : Fintype.card (p.rootSet M) = 7 :=
    (card_rootSet_eq_natDegree (pencil_separable hj ht) (IsAlgClosed.splits_codomain _)).trans
      (pencil_degree hl _)
  let e := (Fintype.equivFinOfCardEq hc).symm
  let z : Label → M := fun i => (e i).val
  have hi : Function.Injective z := Subtype.val_injective.comp e.injective
  have hz (i : Label) : OnPencil j s (z i) :=
    pencil_root.mp ((mem_rootSet_of_ne (show p ≠ 0 from (pencil_monic hl _).ne_zero)).mp
      (e i).property)
  let L := labelField k z
  let u := labelIn k z
  let t := (u 0)^7 / (u 0+1)^j
  have he : L.val t = s := by
    unfold t
    rw [map_div₀,map_pow,map_pow,map_add,map_one]
    exact ((hz 0).solve (by omega)).symm
  have hu : Function.Injective u := fun _ _ he => hi (congrArg L.val he)
  have hr (i : Label) : OnPencil j t (u i) := by
    unfold OnPencil
    apply L.val.injective
    rw [map_mul,map_pow,map_pow,map_add,map_one]
    change (z i)^7 = L.val t * (z i+1)^j
    rw [he]
    exact hz i
  exact ⟨L,t,u,he,hj,fun ha => ht (he ▸ ha.algHom L.val),
    pencil_factor hl hu hr,labelIn_generate k z⟩

end Septic.CurveIndex
