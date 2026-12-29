import Septic.CubicVariation

/-! Записка 49, §7. Градиент однородной формы ветвления
не имеет общего нуля вне начала координат. -/
namespace Septic.Deformation
open Polynomial
variable {F : Type} [Field F] [CharZero F] {v : F} {P Q : F[X]}
noncomputable section

def binary (v : F) (P Q : F[X]) := P^3*Q + C (3*v)*P*Q^3 + C (2*v)*Q^4
def gradP (v : F) (P Q : F[X]) := 3*P^2*Q + C (3*v)*Q^3
def gradQ (v : F) (P Q : F[X]) := P^3 + 3*C (3*v)*P*Q^2 + 4*C (2*v)*Q^3
def wr (P Q : F[X]) := derivative P*Q-P*derivative Q

omit [CharZero F] in
theorem euler (v : F) (P Q : F[X]) :
    P*gradP v P Q + Q*gradQ v P Q = 4*binary v P Q := by
  unfold gradP gradQ binary
  ring

omit [CharZero F] in
theorem chain (v : F) (P Q : F[X]) :
    derivative (binary v P Q) = derivative P*gradP v P Q + derivative Q*gradQ v P Q := by
  unfold gradP gradQ binary
  simp only [derivative_mul,map_add,derivative_C,show P^3 = P*P*P by ring,show Q^3 = Q*Q*Q by ring,
    show Q^4 = Q*Q*Q*Q by ring]
  ring

theorem smooth_gradient (h₀ : v ≠ 0) (h₁ : v+1 ≠ 0) {p q : F}
    (hp : 3*p^2*q+(3*v)*q^3 = 0)
    (hq : p^3+3*(3*v)*p*q^2+4*(2*v)*q^3 = 0) : p = 0 ∧ q = 0 := by
  by_cases hn : q = 0
  · exact ⟨by simpa [hn] using hq,hn⟩
  have ha : p+q = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero
      (mul_ne_zero (show (24:F) ≠ 0 by norm_num) h₀) (pow_ne_zero 3 hn))
    linear_combination 3*q*hq-p*hp
  exfalso
  apply mul_ne_zero (mul_ne_zero (show (3:F) ≠ 0 by norm_num) h₁) (pow_ne_zero 3 hn)
  linear_combination hp - 3*q*(p-q)*ha

theorem gradient_coprime [IsAlgClosed F] (h₀ : v ≠ 0) (h₁ : v+1 ≠ 0)
    (hc : IsCoprime P Q) : IsCoprime (gradP v P Q) (gradQ v P Q) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F _ _).mpr
  intro r
  by_contra! h
  simp only [gradP,gradQ,map_add,map_mul,map_pow,map_ofNat,aeval_C,Algebra.algebraMap_self,
    RingHom.id_apply] at h
  obtain ⟨hp,hq⟩ := smooth_gradient h₀ h₁ h.1 h.2
  exact ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F _ _).mp hc r).elim
    (fun h => h hp) (fun h => h hq)

end
end Septic.Deformation
