import Septic.ReflectDescent
import Septic.FreeParameter

/-! Записка 50. Формула (1). Поле цели чисто трансцендентно степени два над полем источника. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

def Ruled (D Y : IntermediateField k M) : Prop :=
  D ≤ Y ∧ ∃ s₁ s₂ : M, AlgebraicIndependent D ![s₁,s₂] ∧
    Y = D⟮s₁,s₂⟯.restrictScalars k ∧ Algebra.trdeg D D⟮s₁,s₂⟯ = 2

theorem pair_trdeg {F : Type} [Field F] [Algebra F M] {p q : M}
    (h : AlgebraicIndependent F ![p,q]) : Algebra.trdeg F F⟮p,q⟯ = 2 :=
  (Curve.closure_dimension F (C := F⟮p,q⟯) (E := M)).symm.trans (pair_dimension h)

variable [CharZero k] [CharZero M]

theorem ruled_target
    (ht : Function.Injective t) (hz : Function.Injective z) (hl : QuadMap t z)
    (rt : crossRank k t = 1) (rz : 3 ≤ crossRank k z) (h : FreeCross k t) :
    Ruled (crossField k t) (crossField k z) := by
  let D := crossField k t
  let Y := crossField k z
  have hy : D ≤ Y := descend_over ht hz hl rt rz h
  obtain ⟨t',_,h₁⟩ := finite_frame k ht
  let T := algebraMap D M ∘ t'
  have htD (i) : T i ∈ D := (t' i).property
  have hi : Function.Injective T := h₁.injective ht
  obtain ⟨p,q,hp,htp,htq⟩ := projection_chart (hl.pre h₁.symm) hz htD (le_of_eq rt) rz
  have hu : AlgebraicIndependent D ![q,p] := independent_pair_iff.mpr ⟨htp,htq⟩
  obtain ⟨hpY,hqY⟩ := hp.recover_over hi hz (fun i => hy (htD i)) le_rfl
  refine ⟨hy,q,p,hu,le_antisymm ?_ ?_,pair_trdeg hu⟩
  · apply hp.defined
    · exact fun i => D⟮q,p⟯.algebraMap_mem (⟨_,htD i⟩ : D)
    · exact subset_adjoin D _ (by simp)
    · exact subset_adjoin D _ (by simp)
  rw [restrictScalars_adjoin_eq_sup]
  apply sup_le hy
  apply adjoin_le_iff.mpr
  intro x hx'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx'
  rcases hx' with rfl|rfl
  · exact hqY
  · exact hpY

theorem realized_ruled [IsAlgClosed k]
    (ht : Function.Injective t) (hz : Function.Injective z) (hl : QuadMap t z)
    (rt : crossRank k t = 1) (rz : 3 ≤ crossRank k z) (h : Realizes k t) :
    Ruled (crossField k t) (crossField k z) :=
  ruled_target ht hz hl rt rz (free_cross h ht)

end Septic.Descent
