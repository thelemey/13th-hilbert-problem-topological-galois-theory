import Septic.ZeroParameters
import Septic.FixedFields
import Septic.TwoOrThree

/-! Записка 51. Формула (1) и её усиление для любой непостоянной функции правой кривой. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}
open Descent Quarter
variable {B : Frame M}

def Ranks (P D : IntermediateField k M) : Prop :=
  Algebra.trdeg k (↥(P ⊔ D)) = 3 ∧ 2 ≤ Algebra.trdeg k P ∧
  (Algebra.trdeg k P = 2 → ∀ u ∈ D, Transcendental k u → Transcendental P u)

theorem zero_rank [CharZero M] [IsAlgClosed M] (hm : Algebra.trdeg k M = 3)
    (hx : RootLabels a b c x) (h₃ : crossRank k x = 3)
    (he : GraphEq x y B.a B.b B.c B.e) (h : RightChoice k (squared y) t d r)
    (hy : Function.Injective (squared y)) :
    Ranks (parameterField k B d) (crossField k t) := by
  obtain ⟨T,hT,⟨H⟩⟩ := normalize_square (B:=B) he h hy
  have hh := H.rank (septic_hamilton hx) (product_minus_one hx) h₃ hm
  have hu : crossField k T = crossField k t := by unfold crossField; rw [hT.normalized_eq]
  rw [hu] at hh
  exact ⟨hh,two_or_three h.rank hh⟩

theorem Ranks.exclusion {P A : IntermediateField k M} (h : Ranks P D)
    (ha : Algebra.trdeg k A ≤ 1) (hp : ∀ a ∈ P, IsAlgebraic A a) : False := by
  have he : P ≤ (algebraicClosure A M).restrictScalars k :=
    fun a ha => mem_algebraicClosure_iff.mpr (hp a ha)
  have hh : Algebra.trdeg k P ≤ Algebra.trdeg k (algebraicClosure A M) :=
    trdeg_le_of_injective (inclusion he) (inclusion he).injective
  rw [Curve.closure_dimension] at hh
  have ht := h.2.1.trans (hh.trans ha)
  norm_num at ht

end Septic.Parameters
