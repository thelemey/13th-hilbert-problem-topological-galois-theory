import Septic.PriceCubicWeights
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Записка 58. §7. Орбита совместного веса нормализатора двух троек. -/
namespace Septic.Price
open Equiv Module Module.End
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem cubic_square {u : k} (h : u^3 = 1) : (u^2)^2 = u := by
  rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,h,one_mul]

theorem cubic_square_ne {u : k} (h : u^3 = 1) (hu : u ≠ 1) : u^2 ≠ 1 := by
  intro he
  exact hu ((cubic_square h).symm.trans (by rw [he,one_pow]))

theorem cubic_pair_ne {u : k} (h : u^3 = 1) (hu : u ≠ 1) : u ≠ u^2 := by
  intro he
  have hh : u = 1 := by
    calc
      u = u^2 := he
      _ = u^3 := by exact (pow_two u).trans ((congrArg (· * u) he).trans (pow_succ u 2).symm)
      _ = 1 := h
  exact hu hh

theorem weight_injective {u y : k} (h : u^3 = 1) (hu : u ≠ 1) :
    Function.Injective fun i : Fin 4 => (![u,y,u^2,y^2] i,![y,u^2,y^2,u] i) := by
  have hn := cubic_pair_ne h hu
  have hh := cubic_square h
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem orbit_weights {f : G →* Module.End k V} {a b t : G} {u y : k} {v : V}
    (ht : a*t = t*b) (ht' : b*t = t*a^2)
    (hu : u^3 = 1) (hv : (f a).HasEigenvector u v) (hw : (f b).HasEigenvector y v) :
    ∃ z : Fin 4 → V,
      (∀ i, (f a).HasEigenvector (![u,y,u^2,y^2] i) (z i)) ∧
      (∀ i, (f b).HasEigenvector (![y,u^2,y^2,u] i) (z i)) := by
  have hs : a*t = t*b^1 := by rw [pow_one,ht]
  have h₁ := eigen_shift hw hs
  rw [pow_one] at h₁
  have h₂ := eigen_shift hv ht'
  have h₃ := eigen_shift h₂ hs
  rw [pow_one] at h₃
  have h₄ := eigen_shift h₁ ht'
  have h₅ := eigen_shift h₄ hs
  rw [pow_one] at h₅
  have h₆ := eigen_shift h₃ ht'
  rw [cubic_square hu] at h₆
  refine ⟨![v,f t v,f t (f t v),f t (f t (f t v))],?_,?_⟩
  · intro i
    fin_cases i
    · exact hv
    · exact h₁
    · exact h₃
    · exact h₅
  intro i
  fin_cases i
  · exact hw
  · exact h₂
  · exact h₄
  · exact h₆

end Septic.Price
