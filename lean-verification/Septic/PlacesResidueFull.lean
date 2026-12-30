import Septic.PlacesResidueBasis

/-! Записка 59. §3. В первом поколении реализуются все вычеты алгебраического замыкания. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
open HasseWitt IsLocalRing
variable {V : ValuationSubring Ω} {W : ValuationSubring K} {j : Resid W →+* Resid V}

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

theorem residue_full (V : ValuationSubring Ω) (ht : Low k (restrictPlace K V)) :
    ∀ b : Resid V, ∃ y ∈ generation k K Ω, Reduces V y b := by
  obtain ⟨j,hj⟩ := restrict_residue K V
  obtain ⟨D,hD⟩ := lifts_basis hj ht
  let T := algebraicClosure D.val Ω
  letI : IsAlgClosed T := IsAlgClosure.isAlgClosed D.val
  letI : IsAlgClosed (Resid V) := HasseWitt.residue_closed V
  let B := residueOf T V
  letI : IsAlgClosed B := residueOf.closed T V
  letI := j.toAlgebra
  intro b
  obtain ⟨z,hz⟩ := residue_surjective (R:=V) b
  have he : IsAlgebraic (Resid (restrictPlace K V)) b :=
    hj.base.algebraic (show Reduces V z.val b from ⟨z,rfl,hz⟩)
      (Algebra.IsAlgebraic.isAlgebraic z.val)
  have hh : b ∈ algebraicClosure B (Resid V) :=
    mem_algebraicClosure_iff.mpr (transport_algebraic (RingHom.id _) hD he)
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff _ _).mpr inferInstance] at hh
  obtain ⟨c,rfl⟩ := mem_bot.mp hh
  obtain ⟨y,hy⟩ := residueOf.lifts T V c
  have hl : piece Ω D ≤ generation k K Ω := le_iSup (piece Ω) D
  exact ⟨y.val,hl (subset_adjoin K _ (mem_algebraicClosure_iff.mp y.property)),hy⟩

theorem residue_closed (V : ValuationSubring Ω) (ht : Low k (restrictPlace K V)) :
    residueOf (generation k K Ω) V = ⊤ ∧ IsAlgClosed (Resid V) := by
  refine ⟨eq_top_iff.mpr ?_,HasseWitt.residue_closed V⟩
  intro b _
  obtain ⟨y,hy,hb⟩ := residue_full V ht b
  exact ⟨⟨y,hy⟩,hb⟩

end Septic.Places
