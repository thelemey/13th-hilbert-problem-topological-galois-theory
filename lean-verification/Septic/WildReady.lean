import Septic.WildFixedBase

/-! Записка 56. §4. Данные для индукции и спуск обоих утверждений к любому вложенному полю. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω C M N : Type} [Field K] [Field Ω] [Field C] [Field M] [Field N]
    [Algebra K Ω] [Algebra C M] [Algebra C N]
    {j : M →+* Ω} {σ : A7 →* (M ≃ₐ[C] M)} {E : IntermediateField K Ω}
    {a b c y l : Ω} {x : Label → Ω} {S : Set Ω}
variable {p d : Ω}

def Ready (E : IntermediateField K Ω) (x : Label → Ω) (l : Ω) (S : Set Ω) (p : Ω) : Prop :=
  ∃ (C M : Type) (_ : Field C) (_ : Field M) (_ : Algebra C M) (_ : FiniteDimensional C M)
    (j : M →+* Ω) (V : ValuationSubring M) (k : Type) (_ : Field k) (_ : IsAlgClosed k)
    (_ : Algebra k (Resid V)) (_ : CharP (Resid V) 17)
    (σ : A7 →* (M ≃ₐ[C] M)) (τ : A7 →* (Resid V ≃ₐ[k] Resid V))
    (r : Label → M) (t q : M) (u : Resid V),
    Model V σ τ ∧ Inside j σ E ∧
    (∀ i, j (r i) = x i) ∧ (∀ g i, σ g (r i) = r (g • i)) ∧
    j t = l ∧ Reduces V t 14 ∧ j q = p ∧ Reduces V q u ∧ SimplePoles k u ∧
    ∀ d ∈ S, ∃ (w : M) (v : k), j w = d ∧ Reduces V w (algebraMap k (Resid V) v)

variable (h : Ready E x l S p)
include h

theorem Ready.shift (hd : d ∈ S) : Ready E x l S (p+d) := by
  obtain ⟨C,M,_,_,_,_,j,V,k,_,_,_,_,σ,τ,r,t,q,u,m,hE,hx,hr,ht,hl,hq,hu,hp,hs⟩ := h
  obtain ⟨w,v,hw,hv⟩ := hs d hd
  exact ⟨C,M,inferInstance,inferInstance,inferInstance,inferInstance,j,V,k,inferInstance,
    inferInstance,inferInstance,inferInstance,σ,τ,r,t,q+w,_,m,hE,hx,hr,ht,hl,
    by rw [map_add,hq,hw],hu.add hv,hp.shift v,hs⟩

theorem Ready.conclusion [CharZero Ω] [IsAlgClosed Ω] (hx : RootLabels a b c x)
    (he : orientedBase K a b c x ≤ E) (hl : l ∈ E) : Conclusion a b c x E l := by
  obtain ⟨C,M,_,_,_,_,j,V,k,_,_,_,_,σ,τ,r,t,_,_,m,hE,hx',hr,rfl,ht,_⟩ := h
  have hi : Function.Injective r := fun i i' he =>
    hx.inj (by rw [← hx',← hx',he])
  have hu : Function.Injective σ := by
    intro g g' hg
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hi (show r (g • i) = r (g' • i) by rw [← hr,← hr,hg])
  let F := fixedField σ.range
  letI : IsGalois F M := galois_fixed _
  let π := (MonoidHom.ofInjective hu).trans (subgroupEquivAlgEquiv σ.range)
  have hπ : PermutesSeven π r := hr
  have htf : t ∈ F := by
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨g,rfl⟩
    exact hE.lift hl g
  apply descend_conclusion j π hπ hx' hE hx he
  rintro i w hw ⟨s,hs⟩
  exact Frobenius.one_field (l:=(⟨t,htf⟩ : F)) (s:=s) π hπ hi hw hs.symm
    (τ:=τ) m.compatible ht m.curve m.vanishes

end Septic.Wild
