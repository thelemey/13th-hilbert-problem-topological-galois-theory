import Septic.DoubleSwapPolynomial
import Septic.DoubleParameters
import Septic.SixField

/-! Записка 46, лемма 3. Из шести точек ранга хотя бы два
нельзя получить гамильтонову семёрку всеми шестью удвоениями. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}


variable [CharZero k] [CharZero M]

theorem no_all_duplicates (ht : Set.InjOn t {m | m ≠ l})
    (hr : 2 ≤ Algebra.trdeg k (sixField k t l)) :
    ¬ ∀ i, i ≠ l → Hamiltonian (duplicate t l i) := by
  intro hh
  obtain ⟨i,hi⟩ := exists_ne l
  obtain ⟨x,j,hji,hj,h,hx,hj'⟩ := duplicate_normalize ht (hh i hi)
  obtain ⟨hl,hy⟩ := swap_double ht hi hj hji h (hh j hj)
  obtain ⟨b,hb,he⟩ := swap_polynomial hi hj hji hx hl hj'
  have hu : AlgebraicIndependent k ![x i,b] := by
    refine double_parameters (fun D hd => hr.trans ?_) hb
    let f := inclusion (sixField_le k h D hd)
    exact trdeg_le_of_injective f f.injective
  exact other_obstruction hu he hy

theorem no_duplicate [IsAlgClosed k] (r : Realizes k t) (ht : Function.Injective t)
    (hr : crossRank k t = 2) (hi : i ≠ l) : ¬ Hamiltonian (duplicate t l i) := by
  intro hh
  exact no_all_duplicates ht.injOn (sixField_rank r ht hr l) (fun _ => duplicate_move r hh hi)

end Septic
