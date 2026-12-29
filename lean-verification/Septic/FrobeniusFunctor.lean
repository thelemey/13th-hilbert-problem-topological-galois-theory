import Septic.FrobeniusIntrinsic

/-! Записка 54. §5. Совместимость Картье с обратными образами, в том числе несепарабельными. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable (h : CurveField k R) (hx : x ∉ pBase k R)

open Monodromy
variable {S : Type} [Field S] [Algebra k S] [CharP S 17] {s : S}

omit [CharP R 17] [CharP S 17] [IsAlgClosed k] in
theorem Exact.push (he : Exact ω) (u : R →ₐ[k] S) : Exact (Monodromy.push u ω) := by
  obtain ⟨a,rfl⟩ := he
  exact ⟨u a,by simpa only [one_smul,map_one] using (push_pure u 1 a).symm⟩

include h hx

theorem cartier_push (hs : CurveField k S) (ht : s ∉ pBase k S) (u : R →ₐ[k] S) (ω : Ω[R⁄k]) :
    cartier hs ht (push u ω) = push u (cartier h hx ω) := by
  have he := (remainder h hx ω).push u
  rw [map_sub,lastTerm,push_pure,map_mul,map_pow,map_pow,mul_smul] at he
  rw [cartier_mod hs ht he,cartier_scale]
  change _ = push u (digit h hx ω • D k R x)
  rw [push_pure]
  exact congrArg (u (digit h hx ω) • ·) (cartier_log hs ht (u x))

theorem cartier_equivariant (σ : R ≃ₐ[k] R) (ω : Ω[R⁄k]) :
    cartier h hx (action σ ω) = action σ (cartier h hx ω) :=
  cartier_push h hx h hx σ.toAlgHom ω

end Septic.Frobenius
