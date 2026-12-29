import Septic.CriticalList

/-! Записка 51. Число N из (6), усиление при отсутствии специальной пары и следствия для степени и рода. -/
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
namespace Estimates
variable (H : Estimates F X i)

noncomputable def V (H : Estimates F X i) := H.even_fin.toFinset

noncomputable def U (H : Estimates F X i) := (H.even_fin.union H.poles_fin).toFinset

noncomputable def N (H : Estimates F X i) :=
  3 * (H.V.card.choose 4 + (H.U \ special F).card.choose 2)

theorem number :
    H.N = 3 * ((evenValues F (X i)).ncard.choose 4 +
      ((evenValues F (X i) ∪ poleImages F X i) \ {some 0,none}).ncard.choose 2) := by
  have he : (((H.U \ special F) : Finset (Option F)) : Set (Option F)) =
      (evenValues F (X i) ∪ poleImages F X i) \ {some 0,none} := by
    ext z
    simp [U,special]
  rw [← he,Set.ncard_coe_finset,Set.ncard_eq_toFinset_card _ H.even_fin]
  rfl

theorem size : (criticalList H.V H.U).card ≤ H.N := critical_list_bound _ _

theorem ordinary_size :
    ((ordinaryPairs H.V).image criticalOf).card ≤ 3 * (evenValues F (X i)).ncard.choose 4 := by
  rw [Set.ncard_eq_toFinset_card _ H.even_fin]
  exact card_image_le.trans (ordinary_bound H.V)

theorem contained (hs : Located X i S) : S ⊆ H.U ∧ (¬ special F ⊆ S → S ⊆ H.V) :=
  ⟨fun _ ha => (H.even_fin.union H.poles_fin).mem_toFinset.mpr (hs.1 ha),
   fun hn _ ha => H.even_fin.mem_toFinset.mpr (hs.2 hn ha)⟩

theorem forced_even (hc : S.card = 4) (hs : Located X i S) (hn : ¬ special F ⊆ S) :
    4 ≤ H.V.card ∧ 2 ∣ finrank F⟮X i⟯ M := by
  have ht := (H.contained hs).2 hn
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  exact ⟨hc.symm.le.trans (card_le_card ht),H.even ⟨a,hs.2 hn ha⟩⟩

theorem seven_even (hn : 90 ≤ 3 * H.V.card.choose 4) :
    7 ≤ H.V.card ∧ 2 ∣ finrank F⟮X i⟯ M ∧
      3 * (finrank F⟮X i⟯ M : ℤ) ≤ 4 * (gapGenus F M : ℤ)-4 := by
  have hh : 7 ≤ H.V.card := by
    by_contra! h
    have hu := Nat.choose_le_choose 4 (show H.V.card ≤ 6 by omega)
    rw [show Nat.choose 6 4 = 15 by decide] at hu
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.V.card by omega)
  have he := H.even_card
  rw [Set.ncard_eq_toFinset_card _ H.even_fin] at he
  have hu := mul_le_mul_of_nonneg_right (show (7:ℤ) ≤ H.V.card by exact_mod_cast hh)
    (Int.natCast_nonneg (finrank F⟮X i⟯ M))
  refine ⟨hh,H.even ⟨a,H.even_fin.mem_toFinset.mp ha⟩,?_⟩
  unfold V at hu
  omega

end Estimates

end Septic.Parameters
