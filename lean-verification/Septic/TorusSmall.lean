import Septic.TorusGraph
import Septic.TorusSigns
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! Записка 57. §2. Пространство дробей строго отрицательной лексикографической степени. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x y : Fin n → Ω} {a b : Ω}

open MvPolynomial MonomialOrder

def Small (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) (a : Ω) : Prop :=
  a = 0 ∨ ∃ P Q : MvPolynomial (Fin n) k, Q ≠ 0 ∧
    lex.toSyn (lex.degree P) < lex.toSyn (lex.degree Q) ∧ a * aeval x Q = aeval x P

theorem Small.add (ha : Small k x a) (hb : Small k x b) : Small k x (a+b) := by
  rcases ha with rfl|⟨P,Q,hq,hl,he⟩
  · rwa [zero_add]
  rcases hb with rfl|⟨U,W,hw,ht,hf⟩
  · rw [add_zero]
    exact .inr ⟨P,Q,hq,hl,he⟩
  refine .inr ⟨P*W+Q*U,Q*W,mul_ne_zero hq hw,?_,?_⟩
  · rw [lex.degree_mul hq hw,map_add]
    refine lt_of_le_of_lt lex.degree_add_le (sup_lt_iff.mpr ⟨?_,?_⟩)
    · apply lt_of_le_of_lt lex.degree_mul_le
      rw [map_add]
      exact add_lt_add_of_lt_of_le hl le_rfl
    apply lt_of_le_of_lt lex.degree_mul_le
    rw [map_add]
    exact add_lt_add_of_le_of_lt le_rfl ht
  rw [map_mul,map_add,map_mul,map_mul,← he,← hf]
  ring

theorem Small.mul (ha : Small k x a) (hb : Small k x b) : Small k x (a*b) := by
  rcases ha with rfl|⟨P,Q,hq,hl,he⟩
  · exact .inl (zero_mul b)
  rcases hb with rfl|⟨U,W,hw,ht,hf⟩
  · exact .inl (mul_zero a)
  refine .inr ⟨P*U,Q*W,mul_ne_zero hq hw,?_,?_⟩
  · rw [lex.degree_mul hq hw,map_add]
    apply lt_of_le_of_lt lex.degree_mul_le
    rw [map_add]
    exact add_lt_add hl ht
  rw [map_mul,map_mul,← he,← hf]
  ring

theorem Small.smul (c : k) (ha : Small k x a) : Small k x (c • a) := by
  rcases ha with rfl|⟨P,Q,hq,hl,he⟩
  · exact .inl (smul_zero _)
  refine .inr ⟨C c * P,Q,hq,?_,?_⟩
  · apply lt_of_le_of_lt lex.degree_mul_le
    rw [lex.degree_C,zero_add]
    exact hl
  rw [map_mul,aeval_C,Algebra.smul_def,mul_assoc,he]

def smallSpace (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) : Submodule k Ω where
  carrier := {a | Small k x a}
  zero_mem' := .inl rfl
  add_mem' := Small.add
  smul_mem' := fun c _ ha => Small.smul c ha

theorem one_not_small (hi : AlgebraicIndependent k x) : 1 ∉ smallSpace k x := by
  rintro (he : Small k x 1)
  rcases he with he|⟨P,Q,_,hl,hp⟩
  · exact one_ne_zero he
  rw [one_mul] at hp
  have hh := (algebraicIndependent_iff_injective_aeval.mp hi) hp
  exact (ne_of_lt hl) (by rw [hh])

end Septic.Torus
