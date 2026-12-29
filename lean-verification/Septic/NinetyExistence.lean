import Septic.NinetyCurve
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 52. Безусловное существование модели в алгебраическом замыкании k(T). -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

abbrev Ambient (k : Type) [Field k] := AlgebraicClosure (RatFunc k)

noncomputable def coordinate (k : Type) [Field k] : Ambient k :=
  algebraMap (RatFunc k) (Ambient k) RatFunc.X

theorem transcendental (k : Type) [Field k] : Transcendental k (coordinate k) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc k) (Ambient k)).injective).mpr
    RatFunc.transcendental_X

theorem exists_model [CharZero k] (hl : Parameter l) :
    ∃ (L : IntermediateField k (Ambient k)) (t : L) (u : Label → L),
      (t : Ambient k) = coordinate k ∧ Model l t u := by
  letI : CharZero (Ambient k) := charZero_of_injective_algebraMap (algebraMap k (Ambient k)).injective
  exact construct hl (transcendental k)

def FullCover (k : Type) [Field k] [Algebra k M] (s : M) (z : Label → M) : Prop :=
  CurveField k M ∧ IsGalois k⟮s⟯ M ∧ finrank k⟮s⟯ M = 2520 ∧
    ∃ ρ : A7 ≃* (M ≃ₐ[k⟮s⟯] M), ∀ g i, ρ g (z i) = z (g • i)

theorem example_field (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (l : k) (L : IntermediateField k (Ambient k)) (t : L) (u : Label → L),
      (t : Ambient k) = coordinate k ∧ Model l t u ∧ FullCover k t u := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (21:k) (by decide : 0 < 2)
  obtain ⟨L,t,u,he,hm⟩ := exists_model (choose_parameter hx)
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact ⟨_,L,t,u,he,hm,hm.properties⟩

end Septic.Ninety
