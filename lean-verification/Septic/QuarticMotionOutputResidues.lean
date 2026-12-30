import Septic.QuarticMotionOutputField
import Septic.QuarticMotionUniformLimit

/-! Записка 62. §8. Точное поле вычетов ограничения на L(u,v,w). -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}

variable [CharZero M]

set_option maxHeartbeats 800000 in
theorem Limits.output_residues (h : Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p)
    (hx : RootLabels A B Z' X) (hρ : Preserves D V ρ)
    (hy : Function.Injective (values X (quartic U W Z)))
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0) :
    let T := outputField k X U W Z
    let L := (septicField k A B Z' X).restrictScalars k
    let G := L ⊔ adjoin k (Set.range ![U,W,Z])
    let h₁ := outputDifference X ![U,W,Z] 1
    ∃ σ : T →+* Resid V, (∀ a : T, Reduces V (a : M) (σ a)) ∧
      Uniform σ h₁ (adjoin T (coordinateSet X ![U,W,Z])) ∧
      {s | ∃ x ∈ G, Reduces V x s} = Set.range σ := by
  intro T L G h₁
  have ht : T ≤ constants D := adjoin_le_iff.mpr (by rintro _ ⟨l,rfl⟩;exact hs l)
  let σ := ρ.comp (inclusion ht).toRingHom
  have he : σ.comp (algebraMap k T) = ρ.comp (algebraMap k (constants D)) := rfl
  rw [← he] at h
  have hm (a : T) : Reduces V (a : M) (σ a) := hρ (inclusion ht a)
  have hu := h.uniform hx hm (hy.ne (by decide)) (fun l =>
    subset_adjoin k _ (Set.mem_range_self l))
  refine ⟨σ,hm,hu,?_⟩
  have hg : (adjoin T (coordinateSet X ![U,W,Z])).restrictScalars k = G :=
    output_field k U W Z hx
  rw [← hg]
  exact hu.residues

end Septic.QuarticMotion
