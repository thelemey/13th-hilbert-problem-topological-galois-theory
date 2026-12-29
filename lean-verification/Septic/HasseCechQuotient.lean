import Septic.HasseCechCharts
import Septic.HasseDeterminants

/-! Записка 55. §4. Границы комплекса Чеха двух карт и базис факторпространства по отрицательным показателям. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech
open LaurentPolynomial
variable {four : Bool}

abbrev Chains (k : Type) [Field k] (four : Bool) := Parts four → k[T;T⁻¹]

def Boundary (p : Chains k four) : Prop :=
  ∃ l u : Chains k four, p = l + u ∧ (∀ I, Lower (l I)) ∧ (∀ I, Upper (partWeight I) (u I))

noncomputable def read (k : Type) [Field k] (four : Bool) :
    Chains k four →ₗ[k] (Mode four → k) where
  toFun p i := p i.1 (-(i.2.val:ℤ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_apply (p : Chains k four) (i : Mode four) :
    read k four p i = p i.1 (-(i.2.val:ℤ)) := rfl

theorem read_zero (p : Chains k four) : read k four p = 0 ↔ Boundary p := by
  constructor
  · intro hp
    let l : Chains k four := fun I => Finsupp.filter (fun n => 0 ≤ n) (p I)
    refine ⟨l,p-l,(add_sub_cancel _ _).symm,?_,?_⟩
    · intro I n hn
      simp only [l,Finsupp.filter_apply,if_neg (not_le.mpr hn)]
    intro I n hn
    change p I n - l I n = 0
    simp only [l,Finsupp.filter_apply]
    split
    · rw [sub_self]
    rename_i h
    let j : ↥(Ico 1 (partWeight I)) := ⟨(-n).toNat,mem_Ico.mpr (by omega)⟩
    have hh := congrFun hp ⟨I,j⟩
    rw [read_apply,Pi.zero_apply] at hh
    change p I (-(j.val:ℤ)) = 0 at hh
    rw [show -(j.val:ℤ) = n by dsimp [j];omega] at hh
    rw [hh,sub_zero]
  rintro ⟨l,u,rfl,hl,hu⟩
  funext i
  have hn := mem_Ico.mp i.2.property
  change l i.1 (-(i.2.val:ℤ)) + u i.1 (-(i.2.val:ℤ)) = 0
  rw [hl _ _ (by omega),hu _ _ (by omega),zero_add]

noncomputable def representative (v : Mode four → k) : Chains k four := fun I =>
  ∑ j : ↥(Ico 1 (partWeight I)), (Finsupp.single (-(j.val:ℤ)) (v ⟨I,j⟩) : k[T;T⁻¹])

theorem read_representative (v : Mode four → k) : read k four (representative v) = v := by
  funext i
  rcases i with ⟨I,j⟩
  rw [read_apply]
  change (∑ a : ↥(Ico 1 (partWeight I)), Finsupp.single (-(a.val:ℤ)) (v ⟨I,a⟩)) (-(j.val:ℤ)) = _
  rw [Finsupp.finset_sum_apply,sum_eq_single j]
  · rw [Finsupp.single_eq_same]
  · intro a _ ha
    rw [Finsupp.single_apply,if_neg (by simpa using (Subtype.val_injective.ne ha))]
  simp

abbrev H1 (k : Type) [Field k] (four : Bool) :=
  Chains k four ⧸ LinearMap.ker (read k four)

noncomputable def modes (k : Type) [Field k] (four : Bool) :
    H1 k four ≃ₗ[k] (Mode four → k) :=
  (read k four).quotKerEquivOfSurjective (fun v => ⟨representative v,read_representative v⟩)

theorem dimensions (k : Type) [Field k] (four : Bool) :
    Module.finrank k (H1 k four) = if four then 195 else 90 := by
  rw [(modes k four).finrank_eq,Module.finrank_pi]
  cases four
  · exact (Fintype.card_congr (orderModes Table2.valid Table2.ordered rfl)).symm.trans
      (Fintype.card_fin _)
  exact (Fintype.card_congr (orderModes Table4.valid Table4.ordered rfl)).symm.trans
    (Fintype.card_fin _)


end Cech

end Septic.HasseWitt
