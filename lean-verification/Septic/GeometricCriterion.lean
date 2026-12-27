import Septic.ConnectedFiber
import Septic.SurfaceBase
import Septic.TowerCriterion

/-! Записка 39, §§2–5. Геометрический критерий на спектрах
полей функций одного корня и базы. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField TensorProduct

section Fiber
variable {C E M : Type} [Field C] [Field E] [Field M]
    [Algebra C E] [Algebra E M] [Algebra C M] [IsScalarTower C E M]
    [CharZero C] [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (A : IntermediateField E M) (ha : finrank E A = 7) (hc : GeomConnected C E)

include ρ ha hc in
theorem disconnected_iff_new :
    ¬GeomConnected C A ↔ NewAlgebraic C E M := by
  rw [geomConnected_iff]
  rcases seven_or_one A (geomConnected_iff.mp hc) ρ ha with ⟨hn,ht⟩ | ⟨hn,hd⟩
  · exact ⟨fun h => (h ht).elim,fun h => (hn h).elim⟩
  · refine ⟨fun _ => hn,fun _ h => ?_⟩
    rw [h,IntermediateField.finrank_bot] at hd
    contradiction

include ρ ha hc in
theorem disconnected_iff_copies :
    ¬GeomConnected C A ↔ Copies C E A (AlgebraicClosure C) 7 := by
  obtain ⟨hf,hs⟩ := seven_copies (geomConnected_iff.mp hc) ρ A ha (AlgebraicClosure C)
  constructor
  · intro hn
    rcases hs with ⟨h,_⟩ | ⟨_,h⟩
    · exact (h ((disconnected_iff_new ρ A ha hc).mp hn)).elim
    · exact h
  · rintro ⟨e,_⟩
    letI := hf.nontrivial
    exact disconnected_of_product (by decide : 1 < 7)
      e.symm.toRingEquiv.toRingHom e.symm.injective
end Fiber

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]

def SeparatesFiber (k E A : Type) [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] : Prop :=
  ∃ C : IntermediateField k E, Algebra.trdeg k C = 2 ∧ GeomConnected C E ∧
    ¬GeomConnected C A

variable [CharZero E] [Algebra k M] [IsScalarTower k E M] [IsGalois E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (A : IntermediateField E M)

theorem compression_iff_fiber (he : Algebra.trdeg k E = 3) (ha : finrank E A = 7) :
    HasCompression k ρ ↔ SeparatesFiber k E A := by
  rw [compression_iff_surface ρ he]
  constructor
  · rintro ⟨C,ht,hc,hz⟩
    have hg := geomConnected_iff.mpr hc
    exact ⟨C,ht,hg,(disconnected_iff_new ρ A ha hg).mpr hz⟩
  · rintro ⟨C,ht,hc,hz⟩
    exact ⟨C,ht,geomConnected_iff.mp hc,(disconnected_iff_new ρ A ha hc).mp hz⟩

section Tower
variable {Ω : Type} [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K B : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (π : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hπ : ∀ g i, π g (x i) = x (g • i)) (hx : Function.Injective x)
    (hK : Algebra.trdeg k K = 3)

include hπ hx hK in
theorem fiber_iff_drop (i : Label) (ht : Tower K B) (hi : B ⊓ L.restrictScalars k = K) :
    SeparatesFiber k B B⟮stageValue L B (x i)⟯ ↔ Drops k B (stageField L B) Ω := by
  haveI := stage_galois L ht.le
  obtain ⟨τ,hτ⟩ := stage_action π x hπ ht.le hi
  let y := fun j => stageValue L B (x j)
  have hy : Function.Injective y := by
    intro a b he
    exact hx (Subtype.ext (congrArg (fun z : stageField L B => (z : Ω)) he))
  rw [drops_iff_compression τ Ω]
  exact (compression_iff_fiber τ _ (ht.trdeg.trans hK) (degree_seven τ hτ hy i)).symm

include hπ hx hK in
theorem tower_iff_fiber (i : Label) :
    SolvableByTower K L ↔ ∃ B : IntermediateField k Ω, Tower K B ∧
      B ⊓ L.restrictScalars k = K ∧ SeparatesFiber k B B⟮stageValue L B (x i)⟯ := by
  constructor
  · intro hs
    obtain ⟨F,ht,hm⟩ := (solvable_iff_one_label π x hπ hx i).mp hs
    obtain ⟨B,t,hi,hd⟩ := first_stage_drop (L := L) ht (x i).property
      (label_outside π x hπ hx i) hm
    exact ⟨B,t,hi,(fiber_iff_drop π x hπ hx hK i t hi).mpr hd⟩
  · rintro ⟨B,t,hi,hb⟩
    have hd := (fiber_iff_drop π x hπ hx hK i t hi).mp hb
    exact ⟨_,t.snoc (solve_of_drop π x hπ t hi hd),le_sup_right⟩
end Tower

end Septic
