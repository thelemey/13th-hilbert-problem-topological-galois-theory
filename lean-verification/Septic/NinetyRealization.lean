import Septic.NinetyFourier
import Septic.NinetySevenSpectrum
import Septic.NinetyThreePoints

/-! Записка 52. Реализация трёх нужных спектров в одном представлении. Положительная эйлерова характеристика. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]
open Equiv Equiv.Perm
variable {p q : Perm Label} {t : k} {j : Label → ℕ}

variable [CharZero k]

theorem spectral_four (ho : orderOf p = 4) (hs : sign p = 1) (ht : IsPrimitiveRoot t 4) :
    SpectrumAt (permRep k p) t fourList := by
  apply (fourier_basis ht).conjugate
  rw [isConj_iff_cycleType_eq,power_type (Or.inr rfl) fourCycle_order fourCycle_even,
    power_type (Or.inr rfl) ho hs]

theorem spectral_two {x : k} (ho : orderOf p = 2) (hs : sign p = 1)
    (hx : IsPrimitiveRoot x 2) (ht : IsPrimitiveRoot t 4) :
    SpectrumAt (permRep k p) x twoList := by
  have he : orderOf (fourCycle^2) = 2 := by
    rw [orderOf_pow' fourCycle (by decide : (2:ℕ) ≠ 0),fourCycle_order]; rfl
  have hsign : sign (fourCycle^2) = 1 := by rw [map_pow,fourCycle_even,one_pow]
  have hc : IsConj (fourCycle^2) p := by
    rw [isConj_iff_cycleType_eq,power_type (Or.inl rfl) he hsign,power_type (Or.inl rfl) ho hs]
  have ht' : IsPrimitiveRoot (t^2) 2 := ht.pow_of_dvd (by decide) (by decide)
  obtain ⟨C,hC,h⟩ := (fourier_basis ht).square.conjugate hc
  refine ⟨C,hC,fun i r => ?_⟩
  rw [h,ht'.eq_neg_one_of_two_right,hx.eq_neg_one_of_two_right]
  fin_cases i <;> norm_num [twoList,fourList]

noncomputable def wedgeRep (k : Type) [Field k] :
    A7 →* Matrix (LabelSet 3) (LabelSet 3) k :=
  (thirdPower k).comp ((permRep k).comp (alternatingGroup Label).subtype)

theorem wedge_realizes : Realizes k (LabelSet 3) 15 51 105 := by
  intro p q r x y z hp hq hr hx hy hz
  have ht := spectral_two ((Subgroup.orderOf_coe p).trans hp)
    (mem_alternatingGroup.mp p.property) hx hy
  have hf := spectral_four ((Subgroup.orderOf_coe q).trans hq)
    (mem_alternatingGroup.mp q.property) hy
  have hs := spectral_seven ((Subgroup.orderOf_coe r).trans hr) hz
  exact ⟨wedgeRep k,⟨_,ht.wedge,cost_two⟩,⟨_,hf.wedge,cost_four⟩,⟨_,hs.wedge,cost_seven⟩⟩

theorem wedge_euler :
    (Fintype.card (LabelSet 3) : ℤ) * 2610 - (1260*15+630*51+360*105) = 2520 := by
  rw [triple_count]; decide

end Septic.Ninety
