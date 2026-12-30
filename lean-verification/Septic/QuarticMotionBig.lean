import Septic.QuarticMotionMinor
import Septic.Wedge

/-! Записка 62. §6. Два независимых направления проективной точки и замена представителя. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}
variable {k : Type} [Field k] [Algebra k M] {D E : Derivation k M M}

def Big (k : Type) [Field k] [Algebra k M] (u : I → M) : Prop :=
  ∃ D E : Derivation k M M, Free u (D ∘ u) (E ∘ u)

theorem Big.scale {a : M} (h : Big k u) (ha : a ≠ 0) : Big k (a • u) := by
  obtain ⟨D,E,he⟩ := h
  refine ⟨D,E,?_⟩
  intro b c d hh
  obtain ⟨hb,hc,hd⟩ := he (b*a + c*D a + d*E a) (c*a) (d*a) (by
    intro i
    have hi := hh i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Derivation.leibniz] at hi ⊢
    linear_combination hi)
  have hc' := (mul_eq_zero.mp hc).resolve_right ha
  have hd' := (mul_eq_zero.mp hd).resolve_right ha
  rw [hc',hd',zero_mul,zero_mul,add_zero,add_zero] at hb
  exact ⟨(mul_eq_zero.mp hb).resolve_right ha,hc',hd'⟩

theorem Big.reindex (h : Big k u) (e : J ≃ I) : Big k (u ∘ e) := by
  obtain ⟨D,E,hh⟩ := h
  refine ⟨D,E,?_⟩
  intro a b c he
  apply hh
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact he j

theorem Big.before (f : (I → M) →ₗ[M] (J → M))
    (hf : ∀ (D : Derivation k M M) x, f (D ∘ x) = D ∘ f x)
    (h : Big k (f u)) : Big k u := by
  obtain ⟨D,E,hh⟩ := h
  refine ⟨D,E,Free.before f ?_⟩
  rwa [hf D,hf E]

end Septic.QuarticMotion
