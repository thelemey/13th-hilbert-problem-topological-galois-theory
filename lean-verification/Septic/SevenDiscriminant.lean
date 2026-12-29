import Septic.NinetyPolynomial
import Septic.VandermondeSign

/-! Записка 52. Дискриминант унитарной септики как произведение значений производной. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {l t x y s : F}
variable {z : Label → F} {a b : F}

theorem difference_product (z : Label → F) (i : Label) :
    (derivative (sevenPolynomial z)).eval (z i) =
      (∏ j ∈ Ioi i, (z i-z j))*(∏ j ∈ Iio i, (z i-z j)) := by
  let Q := ∏ j ∈ univ.erase i, (X-C (z j))
  have he : sevenPolynomial z = (X-C (z i))*Q :=
    (mul_prod_erase univ (fun j => X-C (z j)) (mem_univ i)).symm
  have hh : univ.erase i = Ioi i ∪ Iio i := by
    ext j
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Ioi,mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hd : Disjoint (Ioi i) (Iio i) :=
    disjoint_left.mpr fun _ hj hk => (mem_Ioi.mp hj).not_ge (mem_Iio.mp hk).le
  simp [he,derivative_mul,Q,eval_prod,hh,prod_union hd]

theorem flip_product (g : Label → Label → F) :
    (∏ i, ∏ j ∈ Iio i, g i j) = ∏ j, ∏ i ∈ Ioi j, g i j := by
  have hh (i : Label) : Iio i = univ.filter (fun j => j < i) := by ext; simp
  have hu (j : Label) : Ioi j = univ.filter (fun i => j < i) := by ext; simp
  simp only [hh,hu,prod_filter]
  exact prod_comm

theorem derivative_product (z : Label → F) :
    ∏ i, (derivative (sevenPolynomial z)).eval (z i) = -(delta z)^2 := by
  simp only [difference_product,prod_mul_distrib]
  rw [flip_product (fun i j => z i-z j),delta_sq,rootDiscriminant]
  have he (i j : Label) : z i-z j = -1*(z j-z i) := by ring
  have hf (i : Label) : ∏ j ∈ Ioi i, (z i-z j) =
      (-1:F)^(Ioi i).card * ∏ j ∈ Ioi i, (z j-z i) := by
    rw [prod_congr rfl fun j _ => he i j,prod_mul_distrib,prod_const]
  have hn : ∑ i : Label, (Ioi i).card = 21 := by decide
  simp only [hf,prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum,hn]
  ring

end Septic.Ninety
