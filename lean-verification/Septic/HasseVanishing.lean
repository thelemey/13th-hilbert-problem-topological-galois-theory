import Septic.HasseDeterminants
import Septic.HasseTranspose
import Septic.HasseEuler

/-! Записка 55. §5. Критерий обращения семейства многочленов в нуль по точности преобразованных дифференциалов. -/
namespace Septic.HasseWitt
open Finset Polynomial Frobenius
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t : M}
    {d : Derivation k M M}
variable [IsAlgClosed k] [CharP k 17] [CharP M 17] {four : Bool}

theorem vanish_of_exact (h : CurveField k M) (hn : t ∉ pBase k M) (ht : d t = t)
    (P : Parts four → k[X]) (hs : ∀ I, (P I).support ⊆ Ico 1 (partWeight I))
    (he : ∀ I, aeval t (transformed P I) ∈ Set.range d) : P = 0 := by
  apply modesOf_eq_zero P hs
  apply left_injective k four
  funext i
  obtain ⟨a,ha⟩ := he i.1
  dsimp only
  rw [transpose_coeff P hs,exact_coeff h hn ht _ a ha.symm,Matrix.zero_vecMul]
  rfl

end Septic.HasseWitt
