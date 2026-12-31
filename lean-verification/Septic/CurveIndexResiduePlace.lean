import Septic.CurveIndexResidueProduct

/-! Записка 04. §2, лемма 3. Частичная специализация ненулевых функций с возможностью нулевого вычета. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G E F : Type} [Field k] [Group G] [Field E] [Field F] [Algebra k E] [Algebra k F]
    {σ : G →* (E ≃ₐ[k] E)} {u : G → E} {c : G → G → kˣ}
    {x y : G} {r : E} {a : F} {β : F ≃ₐ[k] F} {n : ℕ}

structure ScalarPlace (k E F : Type) [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] where
  atValue : E → F → Prop
  uniq : ∀ {b d f}, atValue b d → atValue b f → d = f
  const : ∀ t : k, atValue (algebraMap k E t) (algebraMap k F t)
  mul : ∀ {b d f t}, atValue b d → atValue f t → atValue (b*f) (d*t)
  total : ∀ b : E, (∃ d, atValue b d) ∨ ∃ d, atValue b⁻¹ d
  inv : ∀ {b d}, atValue b d → d ≠ 0 → atValue b⁻¹ d⁻¹

variable {p : ScalarPlace k E F}

def ScalarPlace.over (p : ScalarPlace k E F) (s : E ≃ₐ[k] E) (β : F ≃ₐ[k] F) : Prop :=
  ∀ {b d}, p.atValue b d → p.atValue (s b) (β d)

theorem ScalarPlace.cycle (h : p.over (σ x) β) (hr : p.atValue r a) (n : ℕ) :
    p.atValue (∏ i ∈ range n, σ (x^i) r) (∏ i ∈ range n, (β^i) a) := by
  have he (i : ℕ) : p.atValue (σ (x^i) r) ((β^i) a) := by
    induction i with
    | zero => simpa using hr
    | succ i ih =>
      rw [pow_succ' x,pow_succ' β,map_mul,AlgEquiv.mul_apply,AlgEquiv.mul_apply]
      exact h ih
  induction n with
  | zero => simpa using p.const 1
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ]
    exact p.mul ih (he n)

end Septic.CurveIndex
