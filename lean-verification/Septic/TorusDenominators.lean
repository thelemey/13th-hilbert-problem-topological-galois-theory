import Septic.TorusRing
import Mathlib.RingTheory.Localization.Basic

/-! Записка 57. §2. Представление элементов тора дробями со знаменателями-мономами. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
noncomputable section
open scoped nonZeroDivisors

def denominators (k : Type) [Field k] (n : ℕ) : Submonoid (MvPolynomial (Fin n) k) :=
  Submonoid.closure (Set.range X)

theorem var_denom (k : Type) [Field k] (i : Fin n) : X i ∈ denominators k n :=
  Submonoid.subset_closure (Set.mem_range_self i)

theorem denominators_ne (k : Type) [Field k] (n : ℕ) :
    denominators k n ≤ (MvPolynomial (Fin n) k)⁰ := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨i,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (X_ne_zero _)

theorem map_denominators {R : Type} [CommRing R] [Algebra k R] (f : MvPolynomial (Fin n) k →ₐ[k] R)
    (hu : ∀ i, IsUnit (f (X i))) (a : denominators k n) : IsUnit (f a.val) := by
  have hh : denominators k n ≤ (IsUnit.submonoid R).comap f.toMonoidHom := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hu i
  exact hh a.property

theorem clear_torus (hi : AlgebraicIndependent k x) (a : torus k x) :
    ∃ (P : MvPolynomial (Fin n) k) (Q : denominators k n),
      a * polyToRing k x Q.val = polyToRing k x P := by
  let f := polyToRing k x
  have hz : a ∈ Algebra.adjoin k (Set.range (coord k x) ∪ Set.range (recip k x)) := by
    rw [torus_gen]
    trivial
  refine Algebra.adjoin_induction (p:=fun b _ => ∃ (P : MvPolynomial (Fin n) k)
    (Q : denominators k n), b * f Q.val = f P) ?_ ?_ ?_ ?_ hz
  · rintro b (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨X i,1,by simp [f,polyToRing]⟩
    refine ⟨1,⟨X i,var_denom k i⟩,?_⟩
    change recip k x i * f (X i) = f 1
    rw [map_one,mul_comm,show f (X i) = coord k x i from aeval_X _ _,coord_mul hi]
  · intro c
    exact ⟨C c,1,by simp [f,polyToRing]⟩
  · rintro b d _ _ ⟨p,q,hb⟩ ⟨r,s,hd⟩
    refine ⟨p*s.val + r*q.val,q*s,?_⟩
    rw [Submonoid.coe_mul,map_mul,map_add,map_mul,map_mul,← hb,← hd]
    ring
  rintro b d _ _ ⟨p,q,hb⟩ ⟨r,s,hd⟩
  refine ⟨p*r,q*s,?_⟩
  rw [Submonoid.coe_mul,map_mul,map_mul,← hb,← hd]
  ring

theorem torus_localization (hi : AlgebraicIndependent k x) :
    letI := (polyToRing k x).toAlgebra
    IsLocalization (denominators k n) (torus k x) := by
  letI := (polyToRing k x).toAlgebra
  constructor
  · exact map_denominators (polyToRing k x) fun i => by
      rw [polyToRing,aeval_X]
      exact coord_unit hi i
  · intro a
    obtain ⟨P,Q,he⟩ := clear_torus hi a
    exact ⟨(P,Q),he⟩
  intro p q he
  exact ⟨1,by rw [polyToRing_injective hi he]⟩

end

end Septic.Torus
