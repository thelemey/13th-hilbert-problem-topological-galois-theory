import Septic.TraceBasis

/-! Записка 48, §4. Проверка принадлежности базе в расширении
степени семь посредством следа или шести координат. -/
namespace Septic
open Module IntermediateField
variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem seven_trace_iff [CharZero A] (hd : finrank E A = 7) (y : A) :
    (∃ a : E, algebraMap E A a = y) ↔ 7*y-algebraMap E A (Algebra.trace E A y) = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [Algebra.trace_algebraMap,hd,nsmul_eq_mul,map_mul,map_natCast]
    norm_num
  · intro he
    refine ⟨Algebra.trace E A y / 7,?_⟩
    rw [map_div₀,map_ofNat,div_eq_iff (by norm_num : (7:A) ≠ 0),← sub_eq_zero.mp he,mul_comm]

theorem seven_coordinates [FiniteDimensional E A] {x : A} (hd : finrank E A = 7) (hx : x ∉ (⊥ : IntermediateField E A)) :
    ∃ j : A ≃ₗ[E] (Fin 7 → E), ∀ i l : Fin 7, j (x^i.val) l = if i = l then 1 else 0 := by
  have hi := linearIndependent_pow (K := E) x
  rw [generates_seven E hd hx] at hi
  have hc : Fintype.card (Fin 7) = finrank E A := by simp [hd]
  let b := basisOfLinearIndependentOfCardEqFinrank hi hc
  refine ⟨b.equivFun,fun i l => ?_⟩
  have he : b i = x^i.val := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi hc) i
  rw [← he,b.equivFun_self]

theorem six_vanishing_coefficients (j : A ≃ₗ[E] (Fin 7 → E))
    (hj : ∀ l : Fin 7, j 1 l = if 0 = l then 1 else 0) (y : A) :
    (∃ a : E, algebraMap E A a = y) ↔ ∀ l : Fin 6, j y l.succ = 0 := by
  have he (a : E) : j (algebraMap E A a) = a • j 1 := by
    rw [← map_smul,Algebra.smul_def,mul_one]
  constructor
  · rintro ⟨a,rfl⟩ l
    simp [he,hj,Ne.symm (Fin.succ_ne_zero l)]
  · intro h
    refine ⟨j y 0,j.injective ?_⟩
    rw [he]
    funext l
    cases l using Fin.cases with
    | zero => simp [hj]
    | succ i => simp [hj,h,Ne.symm (Fin.succ_ne_zero i)]

end Septic
