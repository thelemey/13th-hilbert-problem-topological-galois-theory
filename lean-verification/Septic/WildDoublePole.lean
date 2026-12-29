import Septic.WildExponents
import Septic.WildSimple

/-! Записка 56. §6. Двойной полюс точной формы dt. Главная часть и нулевой вычет в параметре 1/t. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero IntermediateField
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {v : Valuation K ℤᵐ⁰} {d : Derivation k K K} {t : K}

open Pic Ninety

def LaurentPair (u f : K) (w : Place k K) (a b : k) : Prop :=
  Value w (u^2 * f) a ∧ Value w ((u^2 * f - algebraMap k K a)/u) b

theorem LaurentPair.unique {u f : K} {w : Place k K} {a b c e : k}
    (h : LaurentPair u f w a b) (h' : LaurentPair u f w c e) : a = c ∧ b = e := by
  obtain rfl := Ninety.unique h.1 h'.1
  exact ⟨rfl,Ninety.unique h.2 h'.2⟩

theorem double_pole (hv : CurvePlace k v) (hp : placeOrder v t = -1)
    (hd : d t⁻¹ = 1) :
    let f := d.liftKaehlerDifferential (D k K t)
    placeOrder v f = -2 ∧ LaurentPair t⁻¹ f ⟨v,hv⟩ (-1) 0 := by
  intro f
  have hn : t ≠ 0 := by rintro rfl;simp [placeOrder] at hp
  have he : f = -(t^2) := by
    unfold f
    rw [Derivation.liftKaehlerDifferential_comp_D]
    have hh := d.leibniz_inv t⁻¹
    rw [inv_inv,smul_eq_mul,hd,mul_one] at hh
    exact hh
  have hu : (t⁻¹)^2*f = -1 := by rw [he,inv_pow,mul_neg,inv_mul_cancel₀ (pow_ne_zero _ hn)]
  rw [LaurentPair,hu,map_neg,map_one,sub_self,zero_div]
  refine ⟨?_,?_,vzero _⟩
  · rw [he,placeOrder,v.map_neg,← placeOrder,order_square v hn,hp]
    decide
  simpa only [map_neg,map_one] using value_const (⟨v,hv⟩ : Place k K) (-1)

variable [CharP K 17] [IsAlgClosed k] (h : CurveField k K)
include h

theorem simple_pole_order (hv : CurvePlace k v) (hp : placeOrder v t = -1)
    (hd : d (localParameter v) = 1) : placeOrder v (d t) = -2 := by
  have hn : d ≠ 0 := fun hh => one_ne_zero (hd.symm.trans (by rw [hh];rfl))
  have ho := tame_order h hv hv.parameter hn (x:=t) (by rw [hp];simp)
  rw [hd,order_of_unit v (map_one v),hp] at ho
  omega

theorem nonregular (ht : SimplePoles k t) :
    Exact (D k K t) ∧ D k K t ≠ 0 ∧ ¬ Holomorphic (D k K t) := by
  obtain ⟨v,hv,hp⟩ := ht.exists_pole
  obtain ⟨d,hd⟩ := normalized_derivation h (uniformizer_outside k hv.parameter)
  have ho := simple_pole_order h hv (ht.simple v hv hp) hd
  refine ⟨⟨t,rfl⟩,?_,?_⟩
  · intro he
    rw [← Derivation.liftKaehlerDifferential_comp_D d,he,map_zero] at ho
    simp [placeOrder] at ho
  intro he
  have hi := he d v hv
  rw [Derivation.liftKaehlerDifferential_comp_D,hd,map_one] at hi
  have hh := order_nonneg v hi
  omega

end Septic.Wild
