import Septic.QuarticMotionWholeSpecializations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 62. §9. Нижняя оценка числа точек общего слоя через степень поля. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R L M : Type} [CommRing R] [IsDomain R]
    [Field L] [Field M] [Field Ω] [Algebra R L] [IsFractionRing R L]
    [Algebra R M] [Algebra L M] [IsScalarTower R L M]
    [FiniteDimensional L M] [Algebra.IsSeparable L M]

def PointOver {k : Type} [Field k] (g : R →+* k) (p : integralClosure R M →+* k) :=
  ∀ r : R, p (algebraMap R (integralClosure R M) r) = g r

theorem whole_degree {k : Type} [Field k] [IsAlgClosed k] :
    ∃ r : R, r ≠ 0 ∧ ∀ g : R →+* k, Surjective g → g r ≠ 0 →
      ∀ (I : Type) [Finite I] (v : I → integralClosure R M →+* k),
        (∀ p, PointOver g p → ∃ i, v i = p) → Module.finrank L M ≤ Nat.card I := by
  let Ω := AlgebraicClosure L
  obtain ⟨r,hr,h⟩ := whole_specializations (R:=R) (M:=M) (L:=L) (Ω:=Ω) (k:=k)
  refine ⟨r,hr,fun g hg hgr I _ v hv => ?_⟩
  obtain ⟨f,hi,he⟩ := h g hg hgr
  choose s hs using fun φ => hv (f φ) (he φ)
  have hj : Injective s := fun i j h => hi ((hs i).symm.trans ((congrArg v h).trans (hs j)))
  have hh := Nat.card_le_card_of_injective s hj
  rwa [Nat.card_eq_fintype_card,AlgHom.card] at hh

end Septic.QuarticMotion
