import Septic.CurveIndexOrbitRealization
import Septic.CurveIndexPencilBundle
import Septic.NinetyExistence

/-! Записка 04. §4. Простота идеала обоих полных пересечений. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable [CharZero k] [CharZero M] [IsAlgClosed k]

theorem PencilModel.kernel (m : PencilModel k j s z) :
    sparseIdeal k j =
      RingHom.ker (MvPolynomial.aeval (scaleTuple (lifted j z)) : RootVars k →ₐ[k] M[X]) := by
  apply scale_kernel m.shape m.lift_injective (fun i => (pencil_at m.roots i).lift_root m.shape m.ne)
    (scaled_independent m.shape m.trans)
  obtain ⟨τ,_,hs,_,he⟩ := m.action
  intro i l
  let g := Equiv.swap i l
  refine ⟨(τ g).toAlgHom,?_,?_,he g⟩
  · change τ g (liftU j s) = _
    unfold liftU
    split <;> simp only [map_neg,map_inv₀,map_pow,hs]
  change τ g (liftV j s) = _
  unfold liftV
  split <;> simp only [map_neg,map_inv₀,map_pow,hs]

theorem pencil_exists (k : Type) [Field k] [CharZero k] (hj : j = 1 ∨ j = 2) :
    ∃ (L : IntermediateField k (Ambient k)) (t : L) (u : Label → L),
      (t : Ambient k) = coordinate k ∧ PencilModel k j t u := by
  letI : CharZero (Ambient k) := charZero_of_injective_algebraMap (algebraMap k (Ambient k)).injective
  exact construct_pencil hj (Ninety.transcendental k)

theorem sparse_prime (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hj : j = 1 ∨ j = 2) : (sparseIdeal k j).IsPrime := by
  obtain ⟨L,t,u,_,m⟩ := pencil_exists k hj
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  rw [m.kernel]
  exact RingHom.ker_isPrime _

end Septic.CurveIndex
