import Septic.BranchGradient

/-! Записка 49, §7. Контроль формы ветвления на бесконечности.
Хотя бы один компонент градиента имеет полную степень 3n. -/
namespace Septic.Deformation
open Polynomial
variable {F : Type} [Field F] [CharZero F] {v : F} {P Q : F[X]} {n : ℕ}

omit [CharZero F] in
theorem triple_coeff {A B C : F[X]} (ha : A.natDegree ≤ n)
    (hb : B.natDegree ≤ n) (hc : C.natDegree ≤ n) :
    (A*B*C).coeff (3*n) = A.coeff n*B.coeff n*C.coeff n := by
  rw [show 3*n = n+n+n by omega,
    coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add ha hb)) hc,
    coeff_mul_add_eq_of_natDegree_le ha hb]

omit [CharZero F] in
theorem top_gradient (v : F) (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n) :
    let p := P.coeff n
    let q := Q.coeff n
    (gradP v P Q).coeff (3*n) = 3*p^2*q+(3*v)*q^3 ∧
    (gradQ v P Q).coeff (3*n) = p^3+3*(3*v)*p*q^2+4*(2*v)*q^3 := by
  intro p q
  have ha : gradP v P Q = C 3*(P*P*Q) + C (3*v)*(Q*Q*Q) := by
    rw [gradP,map_ofNat]; ring
  have hb : gradQ v P Q = P*P*P+C (3*(3*v))*(P*Q*Q)+C (4*(2*v))*(Q*Q*Q) := by
    simp only [gradQ,map_mul,map_ofNat]; ring
  rw [ha,hb]
  simp only [coeff_add,coeff_C_mul,triple_coeff hp hp hq,triple_coeff hq hq hq,
    triple_coeff hp hp hp,triple_coeff hp hq hq,p,q]
  constructor <;> ring

theorem full_gradient (h₀ : v ≠ 0) (h₁ : v+1 ≠ 0) (hp : P.natDegree ≤ n)
    (hq : Q.natDegree ≤ n) (hn : n ≤ max P.natDegree Q.natDegree) (hn' : 0 < n) :
    (gradP v P Q).coeff (3*n) ≠ 0 ∨ (gradQ v P Q).coeff (3*n) ≠ 0 := by
  obtain ⟨hl,hr⟩ := top_gradient v hp hq
  rw [hl,hr]
  by_contra! h
  obtain ⟨ha,hb⟩ := smooth_gradient h₀ h₁ h.1 h.2
  rcases le_max_iff.mp hn with h|h
  · rw [← le_antisymm hp h,coeff_natDegree,leadingCoeff_eq_zero] at ha
    simp [ha] at h
    omega
  · rw [← le_antisymm hq h,coeff_natDegree,leadingCoeff_eq_zero] at hb
    simp [hb] at h
    omega

end Septic.Deformation
