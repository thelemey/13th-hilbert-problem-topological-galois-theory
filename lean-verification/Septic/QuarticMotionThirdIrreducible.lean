import Septic.QuarticMotionThirdNorm
import Septic.QuarticMotionNormOne

/-! Записка 62. §6. Неприводимость третьей внешней степени в характеристике нуль. -/
namespace Septic.QuarticMotion
open Finset Equiv Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

noncomputable def thirdRepresentation (k : Type) [Field k] :
    Representation k (Perm Label) (Exterior k) where
  toFun p := thirdAction k p⁻¹
  map_one' := by rw [inv_one,third_one]
  map_mul' p q := by rw [mul_inv_rev,third_mul]

theorem third_irreducible [CharZero k] (W : Submodule k (Exterior k))
    (hW : ∀ p : Perm Label, ∀ x ∈ W, thirdAction k p x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  letI : FiniteDimensional k (Exterior k) := (thirdCoordinates k).symm.finiteDimensional
  refine norm_one_irreducible (ρ:=thirdRepresentation k) ?_ W (fun g => hW g⁻¹)
  change (∑ p : Perm Label, LinearMap.trace k _ (thirdAction k p⁻¹) *
    LinearMap.trace k _ (thirdAction k (p⁻¹)⁻¹)) = _
  rw [← exterior_norm k]
  exact sum_congr rfl fun p _ => by rw [inv_inv,mul_comm]

theorem third_orbit [CharZero k] {x : Exterior k} (hx : x ≠ 0) :
    Submodule.span k (Set.range fun p : Perm Label => thirdAction k p x) = ⊤ := by
  let W := Submodule.span k (Set.range fun p : Perm Label => thirdAction k p x)
  have he (p : Perm Label) : thirdAction k p x ∈ W :=
    Submodule.subset_span (Set.mem_range_self p)
  have hh (p : Perm Label) : W ≤ W.comap (thirdAction k p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    change thirdAction k p (thirdAction k q x) ∈ W
    rw [← Module.End.mul_apply,← third_mul]
    exact he _
  refine (third_irreducible W (fun p _ hy => hh p hy)).resolve_left ?_
  intro h
  have hm := he 1
  rw [third_one,Module.End.one_apply,h,Submodule.mem_bot] at hm
  exact hx hm

end Septic.QuarticMotion
