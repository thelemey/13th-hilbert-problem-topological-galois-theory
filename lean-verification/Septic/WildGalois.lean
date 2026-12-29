import Septic.WildFixedSystem
import Septic.CoverDegree

/-! Записка 56. §2. Ограничение автоморфизмов и сохранение разделяющей координаты при конечном расширении Галуа. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [IsAlgClosed k]
    [CharP K 17] [CharP L 17] [FiniteDimensional K L] [IsGalois K L]
    (h : CurveField k K) (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev inclusion (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] : K →ₐ[k] L :=
  IsScalarTower.toAlgHom k K L

def deck (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] : (L ≃ₐ[K] L) →* (L ≃ₐ[k] L) where
  toFun g := g.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl

omit [CharP K 17] [CharP L 17] [IsAlgClosed k] [FiniteDimensional K L] [IsGalois K L] in
theorem deck_fixes (k : Type) [Field k] [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    (g : L ≃ₐ[K] L) (x : K) :
    deck k K L g (inclusion k K L x) = inclusion k K L x := g.commutes x

theorem separating_up {s : K} (hs : s ∉ pBase k K) : inclusion k K L s ∉ pBase k L := by
  intro he
  obtain ⟨v,_,hv⟩ := mem_powers.mp he
  have hf (g : L ≃ₐ[K] L) : g v = v := by
    apply (frobenius L 17).injective
    rw [frobenius_def,frobenius_def,← map_pow,hv]
    exact g.commutes _
  obtain ⟨x,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  exact hs (mem_powers.mpr ⟨x,IntermediateField.mem_top,
    (algebraMap K L).injective (by rw [map_pow];exact hv)⟩)

omit [CharP K 17] [CharP L 17] [IsAlgClosed k] [FiniteDimensional K L] [IsGalois K L] in
theorem evaluate_pure {R : Type} [Field R] [Algebra k R] (δ : Derivation k R R)
    {s : R} (hd : δ s = 1) (c : R) :
    δ.liftKaehlerDifferential (c • D k R s) = c := by
  rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,hd,smul_eq_mul,mul_one]

include h H in
theorem push_injective : Function.Injective (Monodromy.push (inclusion k K L)) := by
  obtain ⟨s,hs⟩ := has_coordinate h
  obtain ⟨d,hd⟩ := normalized_derivation h hs
  obtain ⟨δ,hδ⟩ := normalized_derivation H (separating_up hs)
  intro x y he
  apply test_one h hd
  rw [normalized_evaluation h hd x,normalized_evaluation h hd y,Monodromy.push_pure,
    Monodromy.push_pure] at he
  have hh := congrArg δ.liftKaehlerDifferential he
  rw [evaluate_pure δ hδ,evaluate_pure δ hδ] at hh
  exact (inclusion k K L).injective hh

end Septic.Wild
