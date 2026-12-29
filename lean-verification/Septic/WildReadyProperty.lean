import Septic.WildLabelEmbedding

/-! Записка 56. §6. Данные индукции дают условие P, включая точность действия и выбор знака квадратного корня. -/
namespace Septic.Wild
open IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {B E : IntermediateField K Ω} {r : K} {x : Label → Ω} {a b c : Ω}

variable {S : Set Ω} {p : Ω} [CharZero Ω]
    (h : Ready E x (algebraMap K Ω ((3+2*r)/9)) S p)
include h

theorem Ready.enlarged (hi : Function.Injective x) {π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x)}
    (hπ : PermutesSeven π (labelIn E x)) : Enlarged π (algebraMap K E r) := by
  obtain ⟨C,M,_,_,_,_,j,V,k,_,_,_,_,σ,τ,y,t,_,_,m,hE,hy,hs,ht,hl,_⟩ := h
  letI : CharZero M := RingHom.charZero j
  have hi' : Function.Injective y := fun i i' he => hi (by rw [← hy,← hy,he])
  have hu : Function.Injective σ := by
    intro g g' hg
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hi' (show y (g • i) = y (g' • i) by rw [← hs,← hs,hg])
  let F := fixedField σ.range
  letI : IsGalois F M := galois_fixed _
  let ρ := (MonoidHom.ofInjective hu).trans (subgroupEquivAlgEquiv σ.range)
  have hρ : PermutesSeven ρ y := hs
  obtain ⟨ι,he,hι⟩ := embedding (j:=j) hπ hρ hy hE
  have hm : Model V ρ.toMonoidHom τ := ⟨m.curve,m.vanishes,m.compatible⟩
  refine ⟨F,M,inferInstance,inferInstance,inferInstance,inferInstance,ρ,ι,V,k,inferInstance,
    inferInstance,inferInstance,inferInstance,τ,he,?_,hm,
    residue_faithful m.compatible (two_ne _) hi' hs⟩
  apply recover_root
  have hh : (3+2*ι (algebraMap E (labelField E x) (algebraMap K E r)))/9 = t := by
    apply j.injective
    simp only [map_div₀,map_add,map_mul,map_ofNat,ht,hι]
    rfl
  rwa [hh]

theorem Ready.property [IsAlgClosed Ω] (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg K Ω = 3)
    (hl : orientedBase K a b c x ≤ E) : Property E x r := by
  have hf := (h.conclusion hx hl (E.algebraMap_mem _)).1
  obtain ⟨π,hπ⟩ := over_labels hi hx ht hl hf
  exact ⟨π,hπ,h.enlarged hx.inj hπ⟩

end Septic.Wild
