import Septic.DisjointLayers
import Septic.FunctionGenus

/-! Записка 46. Без отмеченных точек теорема 1 следует из
переноса мест и суммирования по типам. При равных знаках
нормировка спускается в поле констант геометрического слоя. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

variable [CharZero k] [CharZero M]

theorem BranchFiber.equal_signs {D : IntermediateField k M}
    [IsAlgClosed D] {b : SignProfile} (h : BranchFiber y t p q s)
    (hv : CurvePlace D v) (hc : CurveField D M) (ht : ∀ i, t i ∈ D)
    (ho : 0 < diagonalOrder v p q) (hh : HasHamilton y)
    (he : IntrinsicProfile v y t p b) (ha : b.A = ∅) : HamiltonOver D t := by
  obtain ⟨l,hl,z,hz⟩ := h.recenter (D := D) (v := v) (fun a ha => hv.2 ⟨a,ha⟩) ht
  have ht' : ∀ i, (recipAt l ∘ t) i ∈ D := fun i => D.inv_mem (D.sub_mem (ht i) hl)
  obtain ⟨x,hx,hx',hg⟩ := hh
  have hh' : HasHamilton (invRoots l z q y) :=
    ⟨x,hx,hx',hg.trans (inv_roots_projective (chart_ne hz.lq) hz.nz)⟩
  apply HamiltonOver.reciprocal hl ht hz.ht
  refine hz.finite.equal_signs hv hc ht' (hz.diag.symm ▸ ho) hh' ?_ ha
  have hn := div_ne_zero (neg_ne_zero.mpr (chart_ne hz.lq)) hz.nz
  simpa only [IntrinsicProfile,hz.mult,invRoots,mul_div_mul_left _ _ hn] using he

variable [IsAlgClosed k] [IsAlgClosed (fiberBase k y)]

theorem unmarked_genus (r : Realizes k y) (hi : Function.Injective y)
    (hc : CurveField (fiberBase k y) M)
    (hr : Algebra.trdeg k (fiberBase k y) < crossRank k y)
    (hh : HasHamilton y) (H : BranchFiber y t p q s) (ht : ∀ i, t i ∈ fiberBase k y)
    (hn : Unmarked (fiberBase k y) t p q) :
    let D := fiberBase k y
    DisjointLayers D t p q ∧ EvenLayers D t p ∧ EvenLayers D t q ∧
      16 ≤ gapGenus D M ∧ (¬ HamiltonOver D t → 33 ≤ gapGenus D M) := by
  intro D
  have ha := (H.disjoint_iff ht).mpr hn
  obtain ⟨h₁,h₂⟩ := H.even_layers ht ha
  obtain ⟨S,hs⟩ := fiber_places hc y t p q s
  obtain ⟨δ,hδ⟩ := hc.derivation
  have hg := hc.seven_bound hδ (hc.canonical_le hδ)
  have hp : 0 < mapDegree S id p + mapDegree S id q := by
    rcases H.some_nonconstant ht hr with hu|hu
    · have hh' := hc.positive hs.valid hs.left hu
      omega
    · have hh' := hc.positive hs.valid hs.right hu
      omega
  have hf : FiberFamily D S id y t p q s (gapGenus D M) :=
    ⟨H,fun w hw a ha => (hs.valid w hw).2 ⟨a,ha⟩,ht,hp,hs.sums,
      hg S t p hs.valid hs.left ht H.inj H.left,hg S t q hs.valid hs.right ht H.inj H.right⟩
  obtain ⟨d,hb,hd⟩ := hf.balance (H.free r hi)
  have ho (w) (hw : w ∈ diagonalSet S id p q) : (d w).mark = none := by
    by_contra he
    obtain ⟨i,hi'⟩ := Option.ne_none_iff_exists'.mp he
    obtain ⟨hw',hu⟩ := mem_filter.mp hw
    exact ((hd w hw).intrinsic.1 i |>.mp hi').ne' (hn w (hs.valid w hw') hu i)
  have hu := hf.weighted_transport hs.cover r hi hd ho
  obtain ⟨_,hg',hg''⟩ := hb.unmarked_bounds ho hu
  refine ⟨ha,h₁,h₂,hg',fun h₀ => (hg'' ?_).2⟩
  intro w hw he
  obtain ⟨hw',ho'⟩ := mem_filter.mp hw
  exact h₀ (H.equal_signs (hs.valid w hw') hc ht ho' hh (hd w hw).intrinsic he)

end Septic
