import Septic.ImageTransport

/-! Записка 45. Одно равенство на первой метке переносится на всю
орбиту. Если ранг падает, дробно-линейная ветвь исключается. -/
namespace Septic
open IntermediateField Polynomial Module
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E B : IntermediateField k Ω} {L : IntermediateField K Ω}
    {M : IntermediateField B Ω} {π : A7 ≃* (M ≃ₐ[B] M)}
    {x y : Label → M} {z : Label → Ω} {P Q : E[X]}

theorem orbit_pair (hx : PermutesSeven π x) (hy : PermutesSeven π y)
    (h : Mobius B (x 0 : Ω) (y 0 : Ω)) : ProjectivePair x y := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn,h₀,he⟩ := h
  let A := algebraMap B M (⟨a,ha⟩ : B)
  let D := algebraMap B M (⟨d,hd⟩ : B)
  let U := algebraMap B M (⟨b,hb⟩ : B)
  let V := algebraMap B M (⟨c,hc⟩ : B)
  have he' : (V*x 0+D)*y 0 = A*x 0+U := by
    apply M.val.injective
    rw [mul_comm]
    exact (eq_div_iff h₀).mp he
  refine ⟨A,U,V,D,fun h => hn (congrArg M.val h),fun i => ?_⟩
  obtain ⟨g,hg⟩ := moveLabel 0 i
  have hh := congrArg (π g) he'
  simp only [A,U,V,D,map_mul,map_add,AlgEquiv.commutes,hx g 0,hy g 0,hg] at hh
  exact hh

theorem square_conjugacy (hx : PermutesSeven π x) (hi : Function.Injective x)
    (hy : PermutesSeven π y) (hr : crossRank k x = 3) (hz : crossRank k y = 2)
    (h : OneSquare B (x 0 : Ω) (y 0 : Ω)) :
    ∃ t : Label → M, PermutesSeven π t ∧ Function.Injective t ∧
      ProjectivePair x t ∧ ProjectivePair (fun i => t i ^ 2) y := by
  rcases h with h | ⟨a,ha,hb⟩
  · have hh := (orbit_pair hx hy h).rank_eq k
    rw [hr,hz] at hh
    exact (by norm_num : (2 : Cardinal) ≠ 3) hh |>.elim
  obtain ⟨t,ht,hi',he,_⟩ := mobius_orbit hx hi ha
  rw [← he] at ha hb
  exact ⟨t,ht,hi',orbit_pair hx ht ha,orbit_pair (PermutesSeven.square π ht) hy hb⟩

theorem Hamilton.of_map {N : Type} [Field N] {w : Label → N} (σ : N →+* Ω)
    (h : Hamilton (σ ∘ w)) : Hamilton w := by
  simpa only [Hamilton,Function.comp_apply,← map_pow,← map_sum,
    map_eq_zero_iff σ σ.injective] using h

end Septic
