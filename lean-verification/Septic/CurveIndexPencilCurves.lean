import Septic.CurveIndexPencilIntegral
import Septic.CurveIndexPencilIndex
import Septic.CurveIndexPencilAdjunction

/-! Записка 04. §§4, 7. Общая модель нормализации, проективных координат и инвариантов. -/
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
open Price

structure ProjectiveModel (k : Type) [Field k] [Algebra k M] (j : ℕ)
    (x : Label → M) (τ : A7 →* (M ≃ₐ[k] M)) (H : Valuation M ℤᵐ⁰ → ℤ) : Prop where
  curve : CurveField k M
  cone : momentIdeal k j = RingHom.ker (MvPolynomial.aeval (scaleTuple x) : RootVars k →ₐ[k] M[X])
  generates : adjoin k (Set.range (ratios x)) = ⊤
  faithful : Function.Injective τ
  equivariant : ∀ g i, τ g (x i) = x (g.val i)
  degree : ∃ T, Support k H T ∧ ∑ v ∈ T, H v = (pencilDegree j : ℤ)
  invariant : ∀ g (w : Point k M), H (translate (τ g) w).val = H w.val
  nonzero : ∀ i, x i ≠ 0
  regular : ∀ w : Point k M, ∀ i, 0 ≤ placeOrder w.val (x i) + H w.val
  free : ∀ w : Point k M, ∃ i, placeOrder w.val (x i) + H w.val = 0
  canonical : ∀ d : Derivation k M M, d ≠ 0 → ∃ a : M, a ≠ 0 ∧
    ∀ v, CurvePlace k v → canonicalCoeff d v + placeOrder v a = adjDegree j * H v
  genus : gapGenus k M = if j = 1 then 481 else 649
  index : constantIndex (fixedField τ.range) = pencilIndex j
  bundleIndex : Nat.setGcd {n | Bundle τ n} = pencilIndex j

theorem PencilModel.realization [CharZero k] [CharZero M] [IsAlgClosed k]
    (m : PencilModel k j s z) :
    ∃ τ H, ProjectiveModel k j (lifted j z) τ H := by
  obtain ⟨B⟩ := m.layers
  obtain ⟨τ,hi,hs,hz,hx,_⟩ := m.alternating
  obtain ⟨he,hb⟩ := m.even_index hi hs hz
  refine ⟨τ,B.hyperplane,m.fields.1,(moment_ideal_eq k m.shape).trans m.kernel,
    m.projective,hi,hx,⟨_,B.support,B.degree m.shape⟩,fun g => B.stable _ (hs g),
    fun i => (pencil_at m.roots i).lift_ne m.shape m.ne,?_,m.no_base B,
    fun _ hd => m.canonical B hd,m.genus,he,hb⟩
  intro w i
  rw [m.section_order B]
  split <;> decide

theorem projective_models (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hj : j = 1 ∨ j = 2) :
    ∃ (L : IntermediateField k (Ambient k)) (x : Label → L) (τ : A7 →* (L ≃ₐ[k] L)) (H : Valuation L ℤᵐ⁰ → ℤ), ProjectiveModel k j x τ H := by
  obtain ⟨L,t,u,_,m⟩ := pencil_exists k hj
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact ⟨L,_,m.realization⟩

end Septic.CurveIndex
