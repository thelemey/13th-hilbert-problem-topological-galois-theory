import Septic.PairedScales
import Septic.CriticalList

/-! Записка 51. Все отношения коэффициентов матрицы и параметр d принимают не более восьми значений на разбиении. -/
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
variable {z : F}

noncomputable def candidatesAt (B : Frame F) (s : F) :=
  (fourSigns s).biUnion fun z =>
    ({direct B z (otherSign s z), reciprocal B z (otherSign s z)} : Finset (FullData F))

theorem candidates_bound (B : Frame F) (s : F) : (candidatesAt B s).card ≤ 8 := by
  unfold candidatesAt
  refine le_trans (batched_bound _ _ 2 ?_) (Nat.mul_le_mul_right 2 (signs_bound s))
  intro z _
  exact (card_insert_le _ _).trans (by rw [card_singleton])

theorem choose_candidate [CharZero F] (h : RegularFour s) (he : pairing B s = pairing G t) :
    full G t ∈ candidatesAt B s := by
  obtain ⟨z,hz,hz',hu,hq⟩ := choose_unit h he
  refine mem_biUnion.mpr ⟨z,hz,?_⟩
  rcases paired_axes h he with ⟨hb,hc⟩|⟨ha,hd⟩
  · exact mem_insert.mpr (.inl (direct_scale hz' hu hq hb hc))
  have hn : otherSign s z ≠ 0 := by
    unfold otherSign
    split_ifs
    · exact h.nz
    · exact one_ne_zero
  exact mem_insert.mpr (.inr (mem_singleton.mpr (reciprocal_scale hn hu hq ha hd)))

noncomputable def normalizeAt (P : Splitting F) : Finset (FullData F) :=
  if h : ∃ B : Frame F, ∃ s : F, RegularFour s ∧ pairing B s = P then
    candidatesAt h.choose h.choose_spec.choose
  else ∅

theorem normalized_bound (P : Splitting F) : (normalizeAt P).card ≤ 8 := by
  unfold normalizeAt
  split_ifs
  · exact candidates_bound _ _
  simp

theorem normalized_mem [CharZero F] (h : RegularFour s) (B : Frame F) :
    full B s ∈ normalizeAt (pairing B s) := by
  have he : ∃ G : Frame F, ∃ t : F, RegularFour t ∧ pairing G t = pairing B s :=
    ⟨B,s,h,rfl⟩
  rw [normalizeAt,dif_pos he]
  exact choose_candidate he.choose_spec.choose_spec.1 he.choose_spec.choose_spec.2

noncomputable def fullList (V U : Finset (Option F)) :=
  (possiblePairs V U).biUnion normalizeAt

theorem full_list_bound (V U : Finset (Option F)) :
    (fullList V U).card ≤ 8 * (3 * (V.card.choose 4 + (U \ special F).card.choose 2)) := by
  rw [mul_comm 8]
  exact (batched_bound (possiblePairs V U) normalizeAt 8
    (fun P _ => normalized_bound P)).trans (Nat.mul_le_mul_right 8 (list_bound V U (special_card F)))

end Septic.Parameters
