import Septic.WildRationalLift
import Septic.WildResidualSplit
import Septic.WildRegular

/-! Записка 56. §5. Рациональная подстановка в произвольной характеристике и критерий тривиальности стабилизатора. -/
namespace Septic.Wild
open Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω]

structure Scan (K : Type) [Field K] where
  place : ValuationSubring K
  B : Ratio place
  C : Ratio place

namespace Scan
variable (s : Scan K)

def Fits (i : K →+* M) (V : ValuationSubring M) (a b c : M) : Prop :=
  ∃ (j : Resid s.place →+* Resid V) (t : Resid V),
    (∀ r : s.place, Reduces V (i r.val) (j (IsLocalRing.residue s.place r))) ∧
    (letI := j.toAlgebra; Transcendental (Resid s.place) t) ∧
    Reduces V a t ∧ Reduces V b (s.B.value j t) ∧ Reduces V c (s.C.value j t) ∧
    (septic t (s.B.value j t) (s.C.value j t)).Separable

def SplitsIn (a : Ω) (E : IntermediateField K Ω) : Prop :=
  ∀ y : Ω, f a (s.B.lift (algebraMap K Ω) a) (s.C.lift (algebraMap K Ω) a) y = 0 → y ∈ E

theorem trivial [IsAlgClosed Ω] {E : IntermediateField K Ω} [Algebra E M] [Algebra M Ω]
    [IsScalarTower (↥E) M Ω] {i : K →+* M} (hι : (algebraMap M Ω).comp i = algebraMap K Ω)
    {V : ValuationSubring M} {a b c : M} {r : Label → M} (hr : RootLabels a b c r)
    (hs : s.SplitsIn (algebraMap M Ω a) E) (hv : s.Fits i V a b c)
    {g : A7} {σ : M ≃ₐ[E] M} (hg : ∀ l, σ (r l) = r (g • l))
    (h : Preserves V σ) : g = 1 := by
  obtain ⟨j,t,hi,ht,ha,hb,hc,he⟩ := hv
  obtain ⟨_,hB⟩ := s.B.lift_reduces hi ha ht
  obtain ⟨_,hC⟩ := s.C.lift_reduces hi ha ht
  refine trivial_stabilizer hr ha hb hc he (residual_split (Ω:=Ω) ha hB hC ?_) hg h
  intro y hy
  rw [Ratio.lift_map,Ratio.lift_map,hι] at hy
  exact ⟨⟨y,hs y hy⟩,by rw [← IsScalarTower.algebraMap_apply];rfl⟩

end Scan

end Septic.Wild
