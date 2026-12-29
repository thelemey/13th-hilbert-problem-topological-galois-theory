import Septic.PairedCritical
import Septic.ThreeSplits
import Septic.BranchEquation

/-! Записка 51. Из списка разбиений получается список критических пар без увеличения мощности. -/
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

abbrev Splitting (F : Type) := Finset (Finset (Option F))

noncomputable def criticalOf (P : Splitting F) : Fin 3 × Fin 3 → F :=
  if h : ∃ B : Frame F, ∃ s : F, RegularFour s ∧ pairing B s = P then
    criticalData h.choose
  else 0

variable [CharZero F]

theorem critical_of_pair (h : RegularFour s) (B : Frame F) :
    criticalOf (pairing B s) = criticalData B := by
  have he : ∃ G : Frame F, ∃ t : F, RegularFour t ∧ pairing G t = pairing B s :=
    ⟨B,s,h,rfl⟩
  rw [criticalOf,dif_pos he]
  obtain ⟨t,ht,hu⟩ := he.choose_spec
  exact paired_critical ht hu

theorem pair_in_splits (h : RegularFour s) (B : Frame F) :
    pairing B s ∈ splits (supportFour B s) := by
  rw [← duo_union]
  exact in_splits (duo_card B one_ne_zero) (duo_card B h.nz) (h.disjoint B)

noncomputable def special (F : Type) [Field F] : Finset (Option F) := {some 0,none}

theorem special_card (F : Type) [Field F] : (special F).card = 2 := by simp [special]

noncomputable def possiblePairs (V U : Finset (Option F)) :=
  partitionList V U (special F)

theorem pairing_mem {V U : Finset (Option F)} (h : RegularFour s)
    (hu : supportFour B s ⊆ U) (hv : ¬ special F ⊆ supportFour B s → supportFour B s ⊆ V) :
    pairing B s ∈ possiblePairs V U :=
  mem_biUnion.mpr ⟨supportFour B s,in_four_list (h.card B) (special_card F) hu hv,
    pair_in_splits h B⟩

noncomputable def criticalList (V U : Finset (Option F)) :=
  (possiblePairs V U).image criticalOf

omit [CharZero F] in
theorem critical_list_bound (V U : Finset (Option F)) :
    (criticalList V U).card ≤ 3 * (V.card.choose 4 + (U \ special F).card.choose 2) :=
  card_image_le.trans (list_bound V U (special_card F))

noncomputable def ordinaryPairs (V : Finset (Option F)) := (V.powersetCard 4).biUnion splits

omit [CharZero F] [Field F] in
theorem ordinary_bound (V : Finset (Option F)) :
    (ordinaryPairs V).card ≤ 3 * V.card.choose 4 := by
  rw [mul_comm,← card_powersetCard]
  exact batched_bound (V.powersetCard 4) splits 3 fun _ hs =>
    splits_le (mem_powersetCard.mp hs).2.le

end Septic.Parameters
