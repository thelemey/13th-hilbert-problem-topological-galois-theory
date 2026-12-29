import Septic.NinetySeparate
import Septic.NinetyConstantSections
import Septic.NinetyPencil

/-! Записка 52. Усреднение с коэффициентами из исходного расширения даёт свободную систему над меньшим полем. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {K N : Type} [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
    [IsScalarTower k K N] {j : M →ₐ[k] N} {q : Place K N} {u : Label → N}
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed K] [CharZero K] [CharZero N]
    (m : Model l s z) (m' : Model (algebraMap k K l) (j s) u)
variable (B : Layers l s) (D : Layers (algebraMap k K l) (j s))
variable {P G : Type} [Field P] [Algebra k P] [Algebra P K]
    [Group G] [Fintype G] (τ : G →* (P ≃ₐ[k] P)) (ρ : G →* (M ≃ₐ[k⟮s⟯] M))

noncomputable def translated (j : M →ₐ[k] N) (t : P) (x : M) : N :=
  ∑ g : G, algebraMap P K (τ g t) • j (ρ g x)

noncomputable def averagedSpace (B : Layers l s) (j : M →ₐ[k] N) : Submodule k N :=
  Submodule.span k {y | ∃ (t : P) (x : M), x ∈ B.sections ∧ y = translated (K:=K) τ ρ j t x}

include m m' in
theorem averaged_generates (hi : Function.Injective τ) :
    Generates D (averagedSpace (K:=K) τ ρ B j) := by
  have hh (x : M) (hx : x ∈ B.sections) (g : G) : j (ρ g x) ∈ D.sections :=
    section_extended m m' B D (B.translate (ρ g) hx)
  constructor
  · suffices averagedSpace (K:=K) τ ρ B j ≤ D.sections.restrictScalars k from fun _ hy => this hy
    apply Submodule.span_le.mpr
    rintro y ⟨t,x,hx,rfl⟩
    exact D.sections.sum_mem (fun g _ => D.sections.smul_mem _ (hh x hx g))
  intro q
  obtain ⟨x,hx,hn,he⟩ := extended_free m m' B D q
  let f (g : G) : P →+* K := (algebraMap P K).comp (τ g).toRingEquiv.toRingHom
  have hf : Function.Injective f := by
    intro g r h
    exact hi (AlgEquiv.ext fun t => (algebraMap P K).injective (DFunLike.congr_fun h t))
  have hr : Reaches D q (j (ρ 1 x)) := by
    rw [map_one]
    exact reaches_iff.mpr ⟨(_root_.map_ne_zero j).mpr hn,he⟩
  obtain ⟨t,ht⟩ := separate_section f hf _ (hh x hx) 1 hr
  exact ⟨translated (K:=K) τ ρ j t x,Submodule.subset_span ⟨t,x,hx,rfl⟩,ht⟩

include m m' in
theorem averaged_pencil (hi : Function.Injective τ) :
    ∃ a ∈ averagedSpace (K:=K) τ ρ B j, ∃ b ∈ averagedSpace (K:=K) τ ρ B j,
      Pencil D a b ∧ Transcendental K (b/a) ∧ finrank K⟮b/a⟯ N = 90 := by
  have H := averaged_generates m m' B D τ ρ hi
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.two.card by rw [D.two_card]; decide)
  obtain ⟨a,ha,hr⟩ := H.reaches ⟨v,((D.two_mem _).mp hv).1⟩
  obtain ⟨b,hb,hp⟩ := H.partner m'.properties.1 ha (reaches_iff.mp hr).1
  exact ⟨a,ha,b,hb,hp,hp.degree m'.properties.1⟩

end Septic.Ninety
