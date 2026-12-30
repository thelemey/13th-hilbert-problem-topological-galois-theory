import Septic.PlacesMaximum
import Septic.PlacesExpansion
import Septic.PlacesCyclic

/-! Записка 59. §5. При регулярности поля вычетов расширение констант не создаёт новых значений. -/
namespace Septic.Places
open IntermediateField Module Finset
open scoped Classical TensorProduct
variable {C k H Ω : Type} [Field C] [Field k] [Field H] [Field Ω] [Algebra C k]
    [Algebra C H] [Algebra C Ω] [Algebra H Ω] [IsScalarTower C H Ω]
open HasseWitt
variable {M : Type} [Field M] [Algebra C M] [CharZero C] [Algebra.IsAlgebraic C k]
    {V : ValuationSubring Ω} [Algebra M (Resid V)] [Algebra C (Resid V)]
    [IsScalarTower C M (Resid V)] {i : k →ₐ[C] Ω} {r : k →ₐ[C] Resid V}

variable (hh : BaseResidue H M V) (hc : algebraicClosure C M = ⊥)
    (ht : adjoin H (Set.range i) = ⊤) (hr : ∀ a, Reduces V (i a) (r a))

include hh hc ht hr

theorem regular_cyclic {t : Ω}
    (h : CyclicOn V t (Set.range (algebraMap H Ω))) :
    CyclicOn V t Set.univ := by
  intro z _ hn
  obtain ⟨D,hd,f,rfl⟩ := expansion i ht z
  have hf : ∃ j, f j ≠ 0 := by
    by_contra! hz
    exact hn (by simp [hz])
  obtain ⟨j,he,_⟩ := maximal_coefficient hh (fun j => hr (finBasis C D j).val)
    (independent_after r hc D) f hf
  have hj : algebraMap H Ω (f j) ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact (map_ne_zero _).mpr hn he
  rw [he]
  exact h _ (Set.mem_range_self _) hj

theorem regular_preserved (σ : Ω ≃+* Ω) (hσ : ∀ a, σ (i a) = i a)
    (hs : ∀ a : H, ∃ b : H, σ (algebraMap H Ω a) = algebraMap H Ω b ∧
      V.valuation (algebraMap H Ω b) = V.valuation (algebraMap H Ω a)) (z : Ω) :
    V.valuation (σ z) = V.valuation z := by
  obtain ⟨D,hd,f,rfl⟩ := expansion i ht z
  choose g hg hv using fun j => hs (f j)
  have he : σ (∑ j, f j • i (finBasis C D j).val) =
      ∑ j, g j • i (finBasis C D j).val := by
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,hg,hσ]
  have hm := maximal_sum hh (fun j => hr (finBasis C D j).val) (independent_after r hc D)
  rw [he,hm g,hm f]
  exact Finset.sup_congr rfl (fun j _ => hv j)

end Septic.Places
