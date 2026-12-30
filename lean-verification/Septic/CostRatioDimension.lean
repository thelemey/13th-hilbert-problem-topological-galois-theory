import Septic.CostRatioBound
import Septic.CostOpenDense

/-! Записка 60. §4. Размерность проективной карты каждой компоненты через поле отношений. -/
namespace Septic.Cost
open Finset Torus IntermediateField Polynomial
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {m n d : ℕ} {x : Fin n → M}

theorem cone_point_bound {r : ℕ} {P : Ideal (RootRing k (m+r))}
    (hp : P ∈ (coneIdeal k m r).minimalPrimes) {x : Fin (m+r) → M}
    (hx : RingHom.ker (MvPolynomial.aeval x) = P)
    (D : IntermediateField k M) (hd : ∀ i, x i ∈ D) :
    (r : Cardinal) ≤ Algebra.trdeg k D := by
  let y (i) : D := ⟨x i,hd i⟩
  have he (f : RootRing k (m+r)) : MvPolynomial.aeval y f = 0 ↔ f ∈ P := by
    rw [← hx,RingHom.mem_ker,← map_eq_zero_iff D.val D.val.injective,Motions.mv_comp]
    rfl
  let φ := Ideal.Quotient.liftₐ P (MvPolynomial.aeval y) (fun f h => (he f).mpr h)
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he f).mp ha)
  exact (cone_dimension hp).2.ge.trans (trdeg_le_of_injective φ hi)

theorem ratio_dimension [CharZero M]
    {P : Ideal (RootRing k (m+(d+1)))} (hp : P ∈ (coneIdeal k m (d+1)).minimalPrimes)
    {x : Fin (m+(d+1)) → M} (hx : RingHom.ker (MvPolynomial.aeval x) = P)
    (a : Fin (m+(d+1))) (ha : x a ≠ 0) :
    Algebra.trdeg k (generated k (fun i => (x a)⁻¹*x i)) = d := by
  let y (i) := (x a)⁻¹*x i
  let D := generated k y
  let T := D⟮x a⟯
  have hm : Moments m x := (cone_moments (k:=k) (r:=d+1) x).mp (by rw [hx];exact hp.1.2)
  have hu : Algebra.trdeg k D ≤ d := anchor_bound k rfl (hm.scale (x a)⁻¹) a (inv_mul_cancel₀ ha)
  have hl (i) : x i ∈ T := by
    have hh := T.algebraMap_mem (inside k y i)
    have he : x a * y i = x i := mul_inv_cancel_left₀ ha _
    exact he ▸ T.mul_mem (mem_adjoin_simple_self D _) hh
  have hs : Algebra.trdeg D T ≤ 1 := by
    have ht : Set.range (fun _ : Unit => x a) = {x a} := by ext; simp
    have ht' := trdeg_generators D (fun _ : Unit => x a)
    rw [ht] at ht'
    simpa using ht'
  have hh : ((d+1 : ℕ) : Cardinal) ≤ Algebra.trdeg k T :=
    cone_point_bound hp hx (T.restrictScalars k) hl
  letI : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr (algebraMap D T).injective
  rw [← trdeg_add_eq k D (A:=T)] at hh
  have ht := hh.trans (add_le_add_left hs (Algebra.trdeg k D))
  obtain ⟨n,hn,he⟩ := Cardinal.exists_nat_eq_of_le_nat hu
  rw [he] at ht
  have he' : d+1 ≤ n+1 := by exact_mod_cast ht
  exact he.trans (congrArg Nat.cast (by omega : n = d))

end Septic.Cost
