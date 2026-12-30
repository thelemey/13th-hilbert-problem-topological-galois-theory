import Septic.CurveIndexStandardCover
import Septic.CurveIndexPencilCurves

/-! Записка 04. §§4, 7. Минимум степени гиперплоского класса среди непостоянных карт в стандартное пространство. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable {x : Label → D} {ρ : A7 →* (D ≃ₐ[k] D)} {i l : Label}


def StandardDegree (k : Type) [Field k] (m : ℕ) : Prop :=
  ∃ (M : Type) (hM : Field M) (hA : Algebra k M) (ρ : A7 →* (M ≃ₐ[k] M))
    (x : Label → M) (f : Valuation M ℤᵐ⁰ → ℤ),
    CurveField k M ∧ Function.Injective ρ ∧ Degree k f m ∧ FreeCoordinates k f x ∧
    (∑ i, x i = 0) ∧ (∃ i l, Transcendental k (x i / x l)) ∧ ProjectiveAction ρ A7.subtype x

theorem standard_example (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    StandardDegree k 120 := by
  obtain ⟨L,t,u,_,m⟩ := pencil_exists k (j:=1) (.inl rfl)
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨ρ,H,r⟩ := m.realization
  let y := lifted 1 u
  refine ⟨L,_,_,ρ,y,H,r.curve,r.faithful,r.degree,⟨r.regular,r.free⟩,?_,?_,?_⟩
  · have hh := (moments_vanish (k:=k) (j:=1) (scaleTuple y)).mp r.cone.le 1
      (by unfold chosen;decide)
    have he := congrArg (Polynomial.eval (1:L)) hh
    simpa [Polynomial.eval_finset_sum,scaleTuple,scaleCoeff] using he
  · by_contra hn
    have hh (i l) : ¬ Transcendental k (y i / y l) := fun h => hn ⟨i,l,h⟩
    have hu : adjoin k (Set.range (ratios y)) ≤ algebraicClosure k L := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_algebraicClosure_iff.mpr (not_not.mp (hh i 0))
    have hg : adjoin k (Set.range (ratios y)) = ⊤ := r.generates
    rw [hg] at hu
    exact m.trans (mem_algebraicClosure_iff.mp (hu (show t ∈ (⊤ : IntermediateField k L) from trivial)))
  intro g
  exact ⟨1,one_ne_zero,fun i => (r.equivariant g i).trans (one_mul _).symm⟩

theorem standard_minimum (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    IsLeast {m | StandardDegree k m} 120 := by
  refine ⟨standard_example k,?_⟩
  rintro m ⟨M,hM,hA,ρ,y,H,h,hi,hd,hx,_,⟨i,l,ht⟩,he⟩
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  exact projective_lower h hi hd hx ht he

end Septic.CurveIndex
