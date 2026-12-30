import Septic.PlacesResidueDrop
import Septic.PlacesTheoremTwo

/-! Записка 59. §4. Семейство всех нормирований над константами с положительным порядком заданной функции. -/
namespace Septic.Places
open HasseWitt IsLocalRing Cardinal
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}
open IntermediateField

def positive (k : Type) [Field k] [Algebra k K] (a : K) : Set (ValuationSubring K) :=
  {V | Over k V ∧ a⁻¹ ∉ V}

theorem over_closed (k K : Type) [Field k] [Field K] [Algebra k K] :
    IsClosed {V : ValuationSubring K | Over k V} := by
  have he : {V : ValuationSubring K | Over k V} =
      ⋂ c : k, {V : ValuationSubring K | algebraMap k K c ∈ V} := by
    ext V
    simp [Over]
  rw [he]
  exact isClosed_iInter fun c => (mem_clopen _).isClosed

theorem positive_compact (k : Type) [Field k] [Algebra k K] (a : K) :
    IsCompact (positive k a) :=
  ((over_closed k K).inter (mem_clopen a⁻¹).compl.isClosed).isCompact

theorem over_char [CharZero k] (h : Over k V) : ringChar (Resid V) = 0 := by
  let i : k →+* V := (algebraMap k K).codRestrict V.toSubring h
  let j := (IsLocalRing.residue V).comp i
  letI : CharZero (Resid V) := (RingHom.charZero_iff j.injective).mp inferInstance
  exact (ringChar.eq_zero _).mpr inferInstance

variable {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    {L : IntermediateField K Ω} [IsGalois K L] {ρ : A7 ≃* (L ≃ₐ[K] L)}
    [CharZero k] [CharZero K] [IsGalois K Ω] [IsAlgClosed Ω]

theorem positive_family (hn : ¬ HasCompression k ρ) (ht : Algebra.trdeg k K ≤ 3) (a : K) :
    ∃ E : IntermediateField K Ω, Original k E ∧ E ⊓ L = ⊥ ∧
      Nonempty (A7 ≃* (composite L E ≃ₐ[E] composite L E)) ∧
      ∀ W : ValuationSubring (composite L E), restrictPlace K W ∈ positive k a →
        decomposition E W = ⊥ := by
  have hh (V : ValuationSubring K) (h : V ∈ positive k a) : Low k V :=
    low_of_nontrivial h.1 (fun e => h.2 (by rw [e];trivial)) ht
  obtain ⟨E,he,_,_,_,hi,_,⟨π,_⟩,hl⟩ := theorem_two hn (positive_compact k a) hh
  refine ⟨E,he,hi,⟨π⟩,fun W hw => (hl W hw).tame ?_⟩
  rw [over_char hw.1]
  decide

end Septic.Places
