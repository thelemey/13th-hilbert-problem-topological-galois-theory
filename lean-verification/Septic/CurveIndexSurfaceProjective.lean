import Septic.CurveIndexSurfaceDegree
import Septic.CostRatioDimension

/-! Записка 04. §7. Ненулевые координаты, точность перестановок и размерность поля отношений. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial Cost Torus IntermediateField
open scoped Classical IntermediateField
variable {k N : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field N] [Algebra k N] {w : Fin 7 → N}

theorem surface_specialize
    (hw : RingHom.ker (aeval w : RootRing k 7 →ₐ[k] N) = coneIdeal k 4 3)
    {p : RootRing k 7} (hp : aeval w p = 0) (i : Label) :
    ∃ x : Label → k, (∀ l, x l = 0 ↔ l = i) ∧ aeval x p = 0 := by
  obtain ⟨x,hx,he⟩ := one_zero k i
  have hm : Moments 4 x := fun j => hx.moments ⟨j.val,by omega⟩
  have hh : p ∈ coneIdeal k 4 3 := by rw [← hw,RingHom.mem_ker];exact hp
  exact ⟨x,he,(cone_moments (k:=k) (m:=4) (r:=3) x).mpr hm hh⟩

theorem surface_nonzero
    (hw : RingHom.ker (aeval w : RootRing k 7 →ₐ[k] N) = coneIdeal k 4 3)
    (i : Label) : w i ≠ 0 := by
  intro hi
  obtain ⟨l,hl⟩ := exists_ne i
  obtain ⟨x,he,hx⟩ := surface_specialize hw (p:=X i) (by simpa using hi) l
  exact hl ((he i).mp (by simpa using hx)).symm

theorem surface_free
    (hw : RingHom.ker (aeval w : RootRing k 7 →ₐ[k] N) = coneIdeal k 4 3)
    {g : Equiv.Perm Label} {c : N} (hc : ∀ i, w (g i) = c*w i) : g = 1 := by
  apply Equiv.ext
  intro i
  obtain ⟨l,hl⟩ := exists_ne i
  have hp : aeval w (X (g i)*X l-X (g l)*X i : RootRing k 7) = 0 := by
    simp only [map_sub,map_mul,aeval_X,hc]
    ring
  obtain ⟨x,he,hx⟩ := surface_specialize hw hp i
  simp only [map_sub,map_mul,aeval_X,(he i).mpr rfl,mul_zero,sub_zero] at hx
  exact (he _).mp ((mul_eq_zero.mp hx).resolve_right (fun h => hl ((he l).mp h)))

theorem surface_ratios [CharZero N]
    (hw : RingHom.ker (aeval w : RootRing k 7 →ₐ[k] N) = coneIdeal k 4 3)
    (a : Label) :
    Algebra.trdeg k (generated k (fun i => (w a)⁻¹*w i)) = 2 := by
  haveI := surface_prime k
  have hp : coneIdeal k 4 3 ∈ (coneIdeal k 4 3).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  simpa using ratio_dimension (m:=4) (d:=2) hp hw a (surface_nonzero hw a)

end Septic.CurveIndex
