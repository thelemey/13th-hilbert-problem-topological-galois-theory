import Septic.HasseTransverse
import Septic.HasseRamification
import Septic.NinetyExistence

/-! Записка 55. §2, лемма 2. Уравнение одного корня удовлетворяет критерию Якоби на обеих картах. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] [CharP k 17] [IsAlgClosed k]
    {a b : k} {u : Label → k}

theorem model (k : Type) [Field k] [CharP k 17] [IsAlgClosed k] :
    ∃ (L : IntermediateField k (Ninety.Ambient k)) (t : L) (u : Label → L),
      (t : Ninety.Ambient k) = Ninety.coordinate k ∧ Cover k t u :=
  construct (Ninety.transcendental k)

theorem critical (hm : 1 < (family a).rootMultiplicity b) :
    (disc (X:k[X])).IsRoot a ∧ (family a).rootMultiplicity b = 2 ∧
      (vertical b).rootMultiplicity a = 1 := by
  obtain ⟨_,_,_,_,m⟩ := model k
  exact m.critical a b hm

def ft (a b : k) := b^3+b^2+6*a^5*b

omit [CharP k 17] [IsAlgClosed k] in
theorem vertical_derivative (a b : k) :
    (derivative (vertical b)).eval a = ft a b := by
  simp only [vertical,ft,derivative_add,derivative_mul,derivative_X_pow,
    derivative_X,derivative_C,derivative_one]
  norm_num
  ring

theorem affine_regular (h : f a a (a^6) b = 0) :
    fx a a (a^6) b ≠ 0 ∨ ft a b ≠ 0 := by
  by_cases hx : fx a a (a^6) b = 0
  · right
    have hn : family a ≠ 0 := (monic_septic _ _ _).ne_zero
    have hm : 1 < (family a).rootMultiplicity b := by
      rw [one_lt_rootMultiplicity_iff_isRoot hn]
      simpa only [IsRoot,family,← coe_aeval_eq_eval,eval_septic,eval_septic_derivative] using And.intro h hx
    have hd := (critical hm).2.2
    have hv : vertical b ≠ 0 := by intro he;simp [he] at hd
    intro ht
    have hh : 1 < (vertical b).rootMultiplicity a := by
      rw [one_lt_rootMultiplicity_iff_isRoot hv]
      exact ⟨by simpa only [IsRoot,vertical,f,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one] using h, (vertical_derivative a b).trans ht⟩
    omega
  exact Or.inl hx

omit [IsAlgClosed k] in
theorem infinite_regular (h : b^7+b = 0) : 7*b^6+1 ≠ 0 := by
  intro hx
  have hn : (6:k) ≠ 0 := by
    exact_mod_cast (show (↑(6:ℕ) : k) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  have he : b = 0 := (mul_eq_zero.mp (show 6*b = 0 by
    linear_combination 7*h-b*hx)).resolve_left hn
  simp [he] at hx

end Septic.HasseWitt
