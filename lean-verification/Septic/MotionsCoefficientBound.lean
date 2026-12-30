import Septic.MotionsRecoverChart
import Septic.MotionsRelativeEstimate

/-! Записка 61. §6. Нижняя граница аффинного ранга с вкладом переменных коэффициентов. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] {n m : ℕ} {f : L[X]} {P : E[X]}
    {ι : Type} {v : ι → E} {x : Fin n → L} {i j : Fin n}

theorem Family.coefficient_bound [CharZero E] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree) (hl : P.natDegree < n) (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤) :
    Algebra.trdeg L E + (min m (n-1-P.natDegree) : ℕ) ≤
      (affRank k (values (algebraMap L E ∘ x) P) i j : Cardinal) := by
  apply h.relative_estimate hi hx hp hj
  rw [chart_field hi hp hl hm hc hj,hg]
  exact ⟨fun z => isAlgebraic_algebraMap (A:=E) (⟨z,by trivial⟩ : (⊤ : IntermediateField L E))⟩

theorem Family.two_on_image [CharZero E] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hp : 0 < P.natDegree) (hl : P.natDegree+1 < n) (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤) (he : ¬ Algebra.IsAlgebraic L E) :
    2 ≤ affRank k (values (algebraMap L E ∘ x) P) i j := by
  have ha := h.coefficient_bound hi hx hp (by omega) hm hc hj hg
  have ht : 1 ≤ Algebra.trdeg L E := one_le_iff_ne_zero.mpr (mt trdeg_eq_zero_iff.mp he)
  have hh : 1 ≤ (↑(min m (n-1-P.natDegree)) : Cardinal) := by
    exact_mod_cast (show 1 ≤ min m (n-1-P.natDegree) by have := h.pos;omega)
  have hb := (add_le_add ht hh).trans ha
  norm_num at hb
  exact_mod_cast hb

end Septic.Motions
