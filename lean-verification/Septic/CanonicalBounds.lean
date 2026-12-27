import Septic.SevenRamification
import Septic.GeometricDegree
import Septic.GeometricAction

/-! Записка 45. Оценки без предположений о нормированиях,
ветвлении и чётности канонической степени. -/
namespace Septic
open IntermediateField
variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    {y : Label → M} {G : IntermediateField k Ω}
    [CharZero k] [CharZero M] [IsAlgClosed k]

def CanonicalBounds (F M : Type) [Field F] [Field M] [Algebra F M] (H : Prop) : Prop :=
  (∃ d : Derivation F M M, d ≠ 0) ∧
  ∀ d : Derivation F M M, d ≠ 0 →
    21 ≤ canonicalDegree d ∧ (H → 27 ≤ canonicalDegree d) ∧
    ∀ g : ℕ, canonicalDegree d ≤ 2*(g:ℤ)-2 → 12 ≤ g ∧ (H → 15 ≤ g)

theorem canonical_bounds [IsAlgClosed (fiberBase k y)] (r : Realizes k y)
    (hi : Function.Injective y) (hf : CurveField (fiberBase k y) M)
    (hr : Algebra.trdeg k (fiberBase k y) < crossRank k y) :
    CanonicalBounds (fiberBase k y) M (HasHamilton y) := by
  refine ⟨hf.derivation,fun d hd => ?_⟩
  have he (g : ℕ) (hg : canonicalDegree d ≤ 2*(g:ℤ)-2) :=
    curve_genus r hi hf hr (hf.seven_bound hd hg)
  refine ⟨?_,fun hh => ?_,he⟩
  · by_contra! h
    have hh := (he 11 (by omega)).1
    omega
  · by_contra! h
    have hh' := (he 14 (by omega)).2 hh
    omega

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem HasHamilton.embed (h : HasHamilton y) (j : M →ₐ[k] Ω) : HasHamilton (j ∘ y) := by
  obtain ⟨x,hx,⟨i,hi⟩,he⟩ := h
  exact ⟨j ∘ x,hx.map j.toRingHom,⟨i,(map_ne_zero_iff j j.injective).mpr hi⟩,
    he.map j.toRingHom⟩

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem CanonicalBounds.weaken {F : Type} [Field F] [Algebra F M] {H H' : Prop}
    (h : CanonicalBounds F M H) (he : H' → H) : CanonicalBounds F M H' := by
  refine ⟨h.1,fun d hd => ?_⟩
  obtain ⟨ha,hb,hc⟩ := h.2 d hd
  exact ⟨ha,hb ∘ he,fun g hg => ⟨(hc g hg).1,(hc g hg).2 ∘ he⟩⟩

omit [CharZero M] in
theorem geometric_bounds [CharZero Ω] [IsAlgClosed Ω] (j : M →ₐ[k] Ω)
    (r : Realizes k y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k M).FG) (ht : Algebra.trdeg k M = 3)
    (hu : Algebra.trdeg k Ω = 3) (hr : crossRank k y = 3)
    (hz : crossRank k (fun i => y i ^ 2) = 2) :
    CanonicalBounds (fiberBase k (fiberEmbedding j y ∘ y))
      (geometricFiber j y) (HasHamilton y) := by
  let J := fiberEmbedding j y
  letI : IsAlgClosed (fiberBase k (J ∘ y)) := geometric_closed j y
  have hh := geometric_curve j y hf ht hu hz
  have hd := (fiber_base (geometric_dimension j y ht hu)
    ((square_rank_map J y).trans hz)).1
  have he : Algebra.trdeg k (fiberBase k (J ∘ y)) < crossRank k (J ∘ y) := by
    rw [hd,crossRank_map,hr]
    norm_num
  exact (canonical_bounds (geometric_realizes j r hi) (J.injective.comp hi) hh he).weaken
    (fun h => h.embed J)

end Septic
