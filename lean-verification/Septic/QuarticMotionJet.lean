import Septic.Reduction

/-! Записка 62. §5. Первый член приращения в произвольном кольце нормирования. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}

def OverBase (V : ValuationSubring M) (r : k →+* Resid V) : Prop :=
  ∀ t : k, Reduces V (algebraMap k M t) (r t)

/-- При c = τ⁻ᵉ второе условие задаёт коэффициент при τᵉ и отсутствие младших приращений. -/
structure Jet (r : k →+* Resid V) (c x : M) (a : k) (u : Resid V) : Prop where
  value : Reduces V x (r a)
  slope : Reduces V (c * (x - algebraMap k M a)) u

namespace Jet

theorem fixed (hr : OverBase V r) (c : M) (a : k) : Jet r c (algebraMap k M a) a 0 :=
  ⟨hr a,by rw [sub_self,mul_zero];exact Reduces.zero V⟩

theorem constant (h : Jet r c (algebraMap k M b) a u) (hr : OverBase V r) :
    a = b ∧ u = 0 := by
  have he := r.injective (h.value.unique (hr b))
  subst b
  exact ⟨rfl,h.slope.unique (fixed hr c a).slope⟩

theorem add (h : Jet r c x a u) (g : Jet r c y b v) : Jet r c (x+y) (a+b) (u+v) := by
  refine ⟨by rw [map_add];exact h.value.add g.value,?_⟩
  rw [map_add,add_sub_add_comm,mul_add]
  exact h.slope.add g.slope

theorem sub (h : Jet r c x a u) (g : Jet r c y b v) : Jet r c (x-y) (a-b) (u-v) := by
  refine ⟨by rw [map_sub];exact h.value.sub g.value,?_⟩
  rw [map_sub,sub_sub_sub_comm,mul_sub]
  exact h.slope.sub g.slope

theorem mul (h : Jet r c x a u) (g : Jet r c y b v) (hr : OverBase V r) :
    Jet r c (x*y) (a*b) (u * r b + r a * v) := by
  refine ⟨by rw [map_mul];exact h.value.mul g.value,?_⟩
  have hh := (h.slope.mul g.value).add ((hr a).mul g.slope)
  rw [map_mul]
  convert hh using 1
  ring

theorem pow (h : Jet r c x a u) (hr : OverBase V r) (n : ℕ) :
    Jet r c (x^n) (a^n) ((n : Resid V) * r a ^ (n-1) * u) := by
  induction n with
  | zero => simpa using fixed hr c 1
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.succ_sub_one]
    have hh := ih.mul h hr
    rw [map_pow] at hh
    convert hh using 1
    cases n <;> simp only [Nat.succ_sub_one,Nat.cast_succ,Nat.cast_zero,pow_succ] <;> ring

end Jet

end Septic.QuarticMotion
