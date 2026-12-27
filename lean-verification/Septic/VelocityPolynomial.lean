import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Записка 47. Сопоставление многочлена в независимых скоростях
с его значением при нулевых скоростях. -/
namespace Septic
open MvPolynomial
variable {M N : Type} [Field M] [Field N] [Algebra M N] {ι : Type} {v : ι → N}
    {x y : N} {a b : M}

def AtRest (v : ι → N) (x : N) (a : M) : Prop :=
  ∃ p : MvPolynomial ι M, aeval v p = x ∧ eval 0 p = a

namespace AtRest

theorem scalar (v : ι → N) (a : M) : AtRest v (algebraMap M N a) a :=
  ⟨C a,aeval_C _ _,eval_C _⟩

theorem speed (v : ι → N) (i : ι) : AtRest v (v i) (0 : M) :=
  ⟨X i,aeval_X _ _,eval_X _⟩

theorem add (h : AtRest v x a) (g : AtRest v y b) : AtRest v (x + y) (a + b) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p+q,map_add _ _ _,map_add _ _ _⟩

theorem sub (h : AtRest v x a) (g : AtRest v y b) : AtRest v (x - y) (a - b) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p-q,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (h : AtRest v x a) (g : AtRest v y b) : AtRest v (x * y) (a * b) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p*q,map_mul _ _ _,map_mul _ _ _⟩

theorem nonzero (h : AtRest v x a) (hv : AlgebraicIndependent M v) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨p,rfl,rfl⟩ := h
  intro he
  exact ha ((hv.eq_zero_of_aeval_eq_zero p he).symm ▸ map_zero (eval 0))

def vanishing (M : Type) [Field M] [Algebra M N] (v : ι → N) : Submodule M N where
  carrier := {x | AtRest v x (0 : M)}
  zero_mem' := ⟨0,map_zero _,map_zero _⟩
  add_mem' {x y} h g := by
    simpa only [add_zero] using add (a := (0 : M)) (b := 0) (v := v) (x := x) (y := y) h g
  smul_mem' a x h := by
    simpa only [Algebra.smul_def,mul_zero] using
      (scalar v a).mul (show AtRest v x (0 : M) from h)

end AtRest
end Septic
