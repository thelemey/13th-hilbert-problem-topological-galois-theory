import Septic.GaloisFour
import Septic.CandidateNumber

/-! Записка 51. Устойчивость множеств V и B и ограничение орбиты критической пары. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {K : Type} [Field K] [Algebra K F]

def Descends (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra F M]
    (X : Label → M) : Prop :=
  ∀ σ : F ≃ₐ[K] F, ∃ τ : M ≃+* M,
    (∀ a : F, τ (algebraMap F M a) = algebraMap F M (σ a)) ∧ ∀ i, τ (X i) = X i

theorem Descends.stable (h : Descends K F X) (σ : F ≃ₐ[K] F) (i : Label) :
    (∀ a ∈ evenValues F (X i), a.map σ ∈ evenValues F (X i)) ∧
    (∀ a ∈ poleImages F X i, a.map σ ∈ poleImages F X i) := by
  obtain ⟨τ,hc,hx⟩ := h σ
  have he (j : Label) : τ (X j) = X ((1:A7) • j) := by rw [hx,one_smul]
  constructor
  · intro a ha
    have hu := even_map (σ:=τ) (τ:=σ.toRingEquiv) hc ha
    rw [hx] at hu
    exact hu
  intro a ha
  have hu := poles_map (σ:=τ) (τ:=σ.toRingEquiv) hc he ha
  rw [one_smul] at hu
  exact hu

theorem Descends.located (h : Descends K F X) (hl : Located X i S) (σ : F ≃ₐ[K] F) :
    Located X i (S.image (Option.map σ)) := by
  obtain ⟨he,hp⟩ := h.stable σ i
  constructor
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact (hl.1 ha).imp (he a) (hp a)
  intro hn z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  apply he a
  apply hl.2 _ ha
  intro hh
  apply hn
  have hu := image_mono (f:=Option.map σ.toRingEquiv) hh
  rw [show ({some 0,none} : Finset (Option F)) = special F from rfl,moved_special] at hu
  exact hu

namespace Estimates
variable [CharZero F] (H : Estimates F X i) (h : Descends K F X)
    (hs : RegularFour s) (hl : Located X i (supportFour B s))
include h hs hl

theorem orbit_in (σ : F ≃ₐ[K] F) :
    σ ∘ criticalData B ∈ criticalList H.V H.U := by
  let G := movedFrame σ.toRingEquiv.toRingHom B
  have hm : Located X i (supportFour G (σ s)) := by
    rw [show supportFour G (σ s) = _ from moved_support σ.toRingEquiv B s]
    exact h.located hl σ
  have ht := hs.move σ.toRingEquiv
  obtain ⟨hu,hv⟩ := H.contained hm
  exact mem_image.mpr ⟨_,pairing_mem ht hu hv,
    (critical_of_pair ht G).trans (moved_data σ.toRingEquiv.toRingHom B)⟩

theorem orbit_ordinary (hn : ¬ special F ⊆ supportFour B s) (σ : F ≃ₐ[K] F) :
    σ ∘ criticalData B ∈ (ordinaryPairs H.V).image criticalOf := by
  let G := movedFrame σ.toRingEquiv.toRingHom B
  have he : supportFour G (σ s) = _ := moved_support σ.toRingEquiv B s
  have hm : Located X i (supportFour G (σ s)) := by rw [he];exact h.located hl σ
  have ht := hs.move σ.toRingEquiv
  have hv := (H.contained hm).2 (by rw [he];exact mt (special_reflect σ.toRingEquiv) hn)
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨hv,ht.card G⟩,
    pair_in_splits ht G⟩,(critical_of_pair ht G).trans (moved_data σ.toRingEquiv.toRingHom B)⟩

end Estimates

end Septic.Parameters
