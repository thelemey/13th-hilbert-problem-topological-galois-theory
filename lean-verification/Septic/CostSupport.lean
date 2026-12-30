import Mathlib.RingTheory.Nullstellensatz

/-! Записка 60. §4. Глобальный критерий приведённости из локальных соотношений с координатами. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {M I : Type} [Field M] {J : Ideal (MvPolynomial I M)}
    {t : I → M} {p D : MvPolynomial I M}

theorem supported_eval (h : ∀ i, D * (X i - C (t i)) ∈ J) (p : MvPolynomial I M) :
    D * (p - C (aeval t p)) ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm,mul_add]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,aeval_X,map_mul]
    have he := J.add_mem (J.mul_mem_left (X i) hp) (J.mul_mem_left (C (aeval t p)) (h i))
    convert he using 1
    ring

def multiplier (J : Ideal (MvPolynomial I M)) (p : MvPolynomial I M) :
    Ideal (MvPolynomial I M) where
  carrier := {d | d * p ∈ J}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change (x+y)*p ∈ J
    rw [add_mul]
    exact J.add_mem hx hy
  smul_mem' := fun r x hx => by
    change r*x*p ∈ J
    rw [mul_assoc]
    exact J.mul_mem_left r hx

theorem supported_mem [IsAlgClosed M] [Finite I]
    (h : ∀ t : I → M, J ≤ RingHom.ker (aeval t) →
      ∃ D : MvPolynomial I M, aeval t D ≠ 0 ∧ ∀ i, D*(X i-C (t i)) ∈ J)
    (hp : ∀ t : I → M, J ≤ RingHom.ker (aeval t) → aeval t p = 0) : p ∈ J := by
  by_contra hn
  have hh : multiplier J p ≠ ⊤ := by
    intro he
    have hu : 1 ∈ multiplier J p := he.symm ▸ (show (1 : MvPolynomial I M) ∈ (⊤ : Ideal _) from trivial)
    exact hn (one_mul p ▸ (show 1*p ∈ J from hu))
  obtain ⟨P,hP,hJ⟩ := Ideal.exists_le_maximal _ hh
  obtain ⟨t,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal M hP
  have ht : J ≤ RingHom.ker (aeval t) := fun q hq =>
    (mem_vanishingIdeal_singleton_iff t q).mp (hJ (Ideal.mul_mem_right p J hq))
  obtain ⟨D,hD,hd⟩ := h t ht
  have hm := supported_eval hd p
  rw [hp t ht,map_zero,sub_zero] at hm
  exact hD ((mem_vanishingIdeal_singleton_iff t D).mp (hJ hm))

end Septic.Cost
