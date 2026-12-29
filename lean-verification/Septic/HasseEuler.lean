import Septic.FrobeniusExpansion

/-! Записка 55. §5. На поле кривой оператор t d/dt удовлетворяет δ¹⁷ = δ. Для точных дифференциалов это даёт уравнения на коэффициенты. -/
namespace Septic.HasseWitt
open Finset Polynomial Frobenius
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t : M}
    {d : Derivation k M M}

noncomputable def euler (P : k[X]) := derivative P * X

theorem euler_coeff (P : k[X]) (i : ℕ) : (euler P).coeff i = P.coeff i * i := by
  cases i with
  | zero => simp [euler]
  | succ i => rw [euler,coeff_mul_X,coeff_derivative,Nat.cast_succ]

theorem euler_eval (ht : d t = t) (P : k[X]) :
    d (aeval t P) = aeval t (euler P) := by
  rw [d.map_aeval,ht,smul_eq_mul,euler,map_mul,aeval_X]

theorem iter_eval (ht : d t = t) (P : k[X]) (n : ℕ) :
    d^[n] (aeval t P) = aeval t (euler^[n] P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,euler_eval ht,
      Function.iterate_succ_apply']

theorem iter_sum (d : Derivation k M M) (b : ℕ → M) (n : ℕ) :
    d^[n] (∑ i ∈ range 17, b i) = ∑ i ∈ range 17, d^[n] (b i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sum]

variable [CharP M 17]

theorem eigen (ht : d t = t) (b : M) (i : ℕ) :
    d (b^17*t^i) = (i:M) * (b^17*t^i) := by
  rw [d.leibniz,derivative_power,smul_zero,add_zero,d.leibniz_pow,
    ht,smul_eq_mul,nsmul_eq_mul,smul_eq_mul]
  cases i with
  | zero => simp
  | succ i => rw [Nat.succ_sub_one,pow_succ];ring

theorem iter_eigen (ht : d t = t) (b : M) (i n : ℕ) :
    d^[n] (b^17*t^i) = (i:M)^n * (b^17*t^i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,
      eigen ht,nsmul_eq_mul,Nat.cast_pow,pow_succ (i:M),mul_assoc]

variable [IsAlgClosed k]

theorem euler_identity (h : CurveField k M) (hn : t ∉ pBase k M) (ht : d t = t) (a : M) :
    d^[17] a = d a := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨b,hb⟩ := decomposition h hn a
  rw [hb,iter_sum d (fun i => (b i)^17*t^i),map_sum]
  apply sum_congr rfl
  intro i _
  rw [iter_eigen ht,eigen ht,show (i:M)^17 = i from frobenius_natCast M 17 i]

theorem exact_coeff [CharP k 17] (h : CurveField k M) (hn : t ∉ pBase k M)
    (ht : d t = t) (P : k[X]) (a : M) (he : aeval t P = d a) (l : ℕ) :
    P.coeff (17*l) = 0 := by
  have hh : euler^[16] P = P := by
    by_contra hne
    apply outside hn
    refine ⟨_,sub_ne_zero.mpr hne,?_⟩
    rw [map_sub,← iter_eval ht,he,sub_eq_zero]
    exact euler_identity h hn ht a
  have hz : (17:k) = 0 := seventeen_eq_zero k
  conv_lhs => rw [← hh]
  rw [show (16:ℕ) = 15+1 from rfl,Function.iterate_succ_apply',euler_coeff,
    Nat.cast_mul,Nat.cast_ofNat,hz,zero_mul,mul_zero]

end Septic.HasseWitt
