import Septic.SwapDouble
import Septic.DoublePolynomial

/-! Записка 46. Выделение одной и той же квартики при
двух различных удвоениях. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}


theorem swap_polynomial [CharZero M] (hi : i ≠ l) (hj : j ≠ l) (hji : j ≠ i)
    (hx : Hamilton x) (hl : x l = x i) (hj' : x j = 1) :
    ∃ b, sevenPolynomial x = doubleFactor (x i) * fourFactor (x i) b ∧
      sevenPolynomial (duplicate x l j) = otherDouble (x i) b := by
  let S := (univ : Finset Label).erase l
  have hi' : i ∈ S := mem_erase.mpr ⟨hi,mem_univ _⟩
  have hj'' : j ∈ S.erase i := mem_erase.mpr ⟨hji,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
  let T := (S.erase i).erase j
  have he : sevenPolynomial x = doubleFactor (x i) * pointsPolynomial T x := by
    rw [sevenPolynomial,pointsPolynomial,← mul_prod_erase _ _ (mem_univ l),
      ← mul_prod_erase _ _ hi',← mul_prod_erase _ _ hj'',hl,hj',map_one,
      doubleFactor,pointsPolynomial]
    unfold T
    ring
  obtain ⟨b,hb⟩ := hamilton_quartic hx he
  refine ⟨b,by rw [he,hb],?_⟩
  have hp : pointsPolynomial T (duplicate x l j) = pointsPolynomial T x := by
    apply prod_congr rfl
    intro m hm
    have hu := (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1
    simp [duplicate,hu]
  rw [otherDouble,← hb,← hp,sevenPolynomial,pointsPolynomial,← mul_prod_erase _ _ (mem_univ l),
    ← mul_prod_erase _ _ hi',← mul_prod_erase _ _ hj'',pointsPolynomial]
  unfold T
  simp only [duplicate,if_true,if_neg hi,if_neg hj,hj',map_one]
  ring

end Septic
