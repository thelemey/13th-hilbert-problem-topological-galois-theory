import Septic.TorusInitial
import Septic.TorusEigenvector
import Septic.TorusProjection

/-! Записка 57. §2. Ограничение потери знаков на одном алгебраическом присоединении. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}

theorem trdeg_algebraic (k K M : Type) [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra.IsAlgebraic K M] :
    Algebra.trdeg k M = Algebra.trdeg k K := by
  rw [← trdeg_add_eq k K (A:=M),trdeg_eq_zero (R:=K),add_zero]

theorem algebraic_bound (hx : AlgebraicIndependent k x)
    (ha : ∀ i, IsAlgebraic D (x i)) (hd : Algebra.trdeg k D ≤ d) : n ≤ d := by
  let A := algebraicClosure D Ω
  let y (i : Fin n) : A := ⟨x i,mem_algebraicClosure_iff.mpr (ha i)⟩
  have hh : AlgebraicIndependent k y := AlgebraicIndependent.of_comp (A.val.restrictScalars k) hx
  have hw : (n : Cardinal) ≤ Algebra.trdeg k A := by
    simpa using hh.cardinalMk_le_trdeg
  rw [trdeg_algebraic k D A] at hw
  exact_mod_cast hw.trans hd

theorem step_bound [Finite G] (hc : ConstantUnits k V) (h₂ : (2 : Resid V) ≠ 0)
    (hi : Inertial V σ) (hd : Fixes σ D) (hz : IsAlgebraic D z)
    (hb : Algebra.trdeg k D ≤ d) (π : Projection G n)
    (ht : ∀ g ∈ pointStab σ z, π.p g = 0) : n ≤ d := by
  choose x hn ha he using fun i : Fin n => eigenvector hd hz (fun g => π.p g i)
    (fun g h => congrFun (π.mul g h) i) (fun g hg => congrFun (ht g hg) i)
  have hf : Flips σ x := by
    intro i
    obtain ⟨g,hg⟩ := π.onto (bit i)
    exact ⟨g,fun j => by rw [he,hg]⟩
  exact algebraic_bound (independent_of_values hc hn (independent_values h₂ hi hf hn)) ha hb

theorem step_split [Finite G] (hc : ConstantUnits k V) (h₂ : (2 : Resid V) ≠ 0)
    (hi : Inertial V σ) (hd : Fixes σ D) (hz : IsAlgebraic D z)
    (hb : Algebra.trdeg k D ≤ d) (π : Projection G n) :
    ∃ r, n ≤ d+r ∧ ∃ q : Projection (pointStab σ z) r,
      ∀ g : pointStab σ z, π.p g.val = 0 → q.p g = 0 := by
  obtain ⟨m,r,he,⟨p,hp⟩,hq⟩ := π.split (pointStab σ z)
  have hm := step_bound hc h₂ hi hd hz hb p hp
  exact ⟨r,by omega,hq⟩

end Septic.Torus
