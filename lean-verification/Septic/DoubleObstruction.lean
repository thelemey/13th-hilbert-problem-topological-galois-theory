import Septic.DoublePolynomial
import Septic.TwoParameterPlace

/-! Записка 46. При независимых коэффициентах второе удвоение
невозможно. Редукция проективной матрицы допускает вырождение,
которое исключается отдельно. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}

variable [CharZero k]

theorem other_obstruction (hi : AlgebraicIndependent k ![a,b])
    (ht : sevenPolynomial t = otherDouble a b) : ¬ HasHamilton t := by
  rintro ⟨x,hx,hn,hp⟩
  obtain ⟨V,j,_,ha,hb⟩ := two_parameter_place hi
  letI : CharZero (Resid V) := residue_charZero j
  obtain ⟨u,hu,he⟩ := reduce_other ha hb ht
  obtain ⟨_,_,_,hw,hh,hn'⟩ := hx.integral V hn
  exact exceptional_regular he hh hn' (hp.symm.reduce hu hw)

end Septic
