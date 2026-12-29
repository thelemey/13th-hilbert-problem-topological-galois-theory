import Septic.HasseInvariantBasis

/-! Записка 55. §5. Фробениус на векторах внешней степени в базисе инвариантных сечений. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open scoped WithZero
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable [CharP k 17] {t : k} {z : Label → k}

noncomputable def phi (k : Type) [Field k] [CharP k 17] (four : Bool) :=
  extendScalars (frobenius k 17) four

theorem frobenius_minor (hi : Function.Injective z)
    (hr : ∀ i, f t t (t^6) (z i) = 0) (J I : Parts four) :
    coefficient z J (phi k four (powerWedge z I)) = (wedgeMatrix t J I).det := by
  let F := coefficient z J
  have he := form_frobenius hr (test_constants F) I
  have hh (L : Parts four) : test F (columns z L) = if J = L then 1 else 0 :=
    on_section hi J L
  simp only [hh,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true] at he
  rw [phi,powerWedge,extend_wedge]
  exact he

theorem frobenius_section (hi : Function.Injective z)
    (hr : ∀ i, f t t (t^6) (z i) = 0) (x : Exterior k four) (J : Parts four) :
    coefficient z J (phi k four x) =
      ∑ I, coefficient z I x ^ 17 * (wedgeMatrix t J I).det := by
  rw [coefficient_rule hi]
  simp only [frobenius_minor hi hr,frobenius_def]

theorem frobenius_integral {x : Exterior k four} {v : Valuation k ℤᵐ⁰}
    (h : ∀ I, v (coefficient (labels k) I x) ≤ 1) (I : Parts four) :
    v (coefficient (labels k) I (phi k four x)) ≤ 1 := by
  rw [phi,standard_extension,frobenius_def,map_pow]
  exact pow_le_one₀ zero_le' (h I)


end Wedges

end Septic.HasseWitt
