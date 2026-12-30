import Mathlib.Topology.Covering

/-! Записка 62. §9. Конечное семейство непрерывных сечений даёт замкнутое отображение. -/
namespace Septic.QuarticMotion
open Set Function Topology
open scoped Classical
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    {p : Y → X} {s : I → X → Y}

omit [DiscreteTopology I] in
theorem finite_sections_closed (hp : Continuous p) (hc : ∀ i, Continuous (s i))
    (he : ∀ i x, p (s i x) = x) :
    IsClosedMap (fun a : X × I => s a.2 a.1) := by
  intro T hT
  let V := fun i : I => (fun x : X => (x,i)) ⁻¹' T
  have hh : (fun a : X × I => s a.2 a.1) '' T = ⋃ i, s i '' V i := by
    ext y
    constructor
    · rintro ⟨⟨x,i⟩,hx,rfl⟩
      exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩
    intro hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    exact ⟨(x,i),hx,rfl⟩
  rw [hh]
  apply isClosed_iUnion_of_finite
  intro i
  have hi : Function.LeftInverse p (s i) := he i
  exact (hi.isClosedEmbedding hp (hc i)).isClosedMap _ (hT.preimage
    (continuous_id.prodMk continuous_const))

theorem finite_sections_product (hp : Continuous p) (hc : ∀ i, Continuous (s i))
    (he : ∀ i x, p (s i x) = x) (hu : ∀ y, ∃! i, s i (p y) = y) :
    ∃ H : Y ≃ₜ X × I, ∀ y, (H y).1 = p y := by
  let g : X × I → Y := fun a => s a.2 a.1
  have hg (a : X × I) : p (g a) = a.1 := he _ _
  have hb : Bijective g := by
    constructor
    · rintro ⟨x,i⟩ ⟨z,j⟩ h
      have hh : x = z := (he i x).symm.trans ((congrArg p h).trans (he j z))
      subst z
      have hij : i = j := (hu (s j x)).unique (by rw [he];exact h) (by rw [he])
      rw [hij]
    intro y
    obtain ⟨i,hi,_⟩ := hu y
    exact ⟨(p y,i),hi⟩
  have hgc : Continuous g := continuous_prod_of_discrete_right.mpr hc
  let H := (Equiv.ofBijective g hb).toHomeomorphOfContinuousClosed hgc
    (finite_sections_closed hp hc he)
  refine ⟨H.symm,fun y => ?_⟩
  have hu' : g (H.symm y) = y := H.apply_symm_apply y
  exact (hg _).symm.trans (congrArg p hu')

end Septic.QuarticMotion
