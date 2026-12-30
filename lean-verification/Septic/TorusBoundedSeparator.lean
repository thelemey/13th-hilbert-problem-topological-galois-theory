import Septic.TorusInertia

/-! Записка 57. §2. Ограниченная дробь, разделяющая место и конечное множество сопряжённых мест. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω} [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))

theorem normalize_fraction {a c : Ω} {r : Resid V}
    (hc : Reduces V c r) (ha : ¬ Reduces V (a+c) 0) :
    ∃ t, Reduces V (a / (a+c)) t ∧ (t = 0 ↔ Reduces V a 0) := by
  obtain ⟨s,hs⟩ := inverse_integral ha
  have hn : a+c ≠ 0 := fun h => ha (h.symm ▸ Reduces.zero V)
  have he : a / (a+c) = 1 - c * (a+c)⁻¹ := by field_simp;ring
  have hu : Reduces V (a / (a+c)) (1-r*s) := by
    rw [he]
    exact (Reduces.one V).sub (hc.mul hs)
  refine ⟨_,hu,?_,?_⟩
  · intro ht
    have hh := hu
    rw [ht] at hh
    have hv := (Reduces.one V).sub hh
    rw [sub_zero] at hv
    have hw := (hh.mul hc).div hv one_ne_zero
    have hq : a/(a+c)*c = a*(1-a/(a+c)) := by field_simp;ring
    have hn' := hv.ne_zero one_ne_zero
    rw [hq,mul_div_cancel_right₀ _ hn',zero_mul,zero_div] at hw
    exact hw
  intro h
  have hv := h.mul hs
  rw [← div_eq_mul_inv,zero_mul] at hv
  exact hu.unique hv

include hc in
theorem separator [Finite G] [Infinite k] :
    ∃ (a : Ω) (r : G → Resid V), (∀ g, Reduces V (σ g a) (r g)) ∧
      r 1 = 0 ∧ ∀ g, g ∉ inertia V σ → r g ≠ 0 := by
  letI := Fintype.ofFinite G
  let s := univ.filter (fun g => g ∉ inertia V σ)
  obtain ⟨x,hx,hs⟩ := distinguish hc s fun _ h => (mem_filter.mp h).2
  have hl : BaseLifts k k V := fun c => ⟨c,hc c⟩
  obtain ⟨c,t,hr,hd⟩ := hl.avoid (fun g => σ g x) (fun _ => 1)
    (fun _ h => zero_ne_one (h.2.unique (Reduces.one V)))
  simp only [mul_one] at hd
  choose r hu hv using fun g => normalize_fraction hr (hd g)
  refine ⟨x / (x + algebraMap k Ω c),r,?_,?_,?_⟩
  · intro g
    rw [map_div₀,map_add,AlgEquiv.commutes]
    exact hu g
  · apply (hv 1).mpr
    rw [map_one]
    exact hx
  intro g hg he
  exact hs g (mem_filter.mpr ⟨mem_univ _,hg⟩) ((hv g).mp he)

theorem reduces_product {ι : Type} [Fintype ι] {x : ι → Ω} {u : ι → Resid V}
    (h : ∀ i, Reduces V (x i) (u i)) :
    Reduces V (∏ i, x i) (∏ i, u i) := by
  choose r hr hs using h
  exact ⟨∏ i, r i,by simp only [map_prod,hr],by simp only [map_prod,hs]⟩

end Septic.Torus
