import Septic.QuarterProjection
import Septic.InvolutionValues

/-! Записка 49, §§1, 3. Семь помеченных точек и одна E-рациональная
проекция. Для получения точки порядка четыре дополнительное
расширение нормированного этапа не требуется. -/
namespace Septic.Quarter
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra E M]
    {ρ : A7 ≃* (M ≃ₐ[E] M)} {x t Y T : Label → M}

theorem avoids (hy : PermutesSeven ρ Y) (hi : Function.Injective Y) (i : Label) :
    Y i ≠ 0 ∧ Y i ≠ 1 ∧ Y i ≠ -1 := by
  simpa only [map_zero,map_neg,map_one] using
    And.intro (Frame.outside hy hi i 0) (And.intro (Frame.outside hy hi i 1) (Frame.outside hy hi i (-1)))

theorem coord_permuted (s : E) (hy : PermutesSeven ρ Y) :
    PermutesSeven ρ (coord (algebraMap E M s) ∘ Y) := by
  intro g i
  simp only [Function.comp_apply,coord,map_div₀,map_add,map_sub,map_one,map_mul,
    AlgEquiv.commutes,hy g i]

theorem ordinate_permuted (s : E) (hy : PermutesSeven ρ Y) (ht : PermutesSeven ρ T) :
    PermutesSeven ρ (fun i => ordinate (algebraMap E M s) (Y i) (T i)) := by
  intro g i
  simp only [ordinate,coord,map_div₀,map_add,map_sub,map_one,map_mul,
    AlgEquiv.commutes,hy g i,ht g i]

variable [CharZero E] [CharZero M]

theorem diagram_projects {s : E} (hs : s ≠ 0) [(curve (algebraMap E M s)).IsElliptic]
    {f : Frame E} (hx : f.On x Y) (hr : f.On t T)
    (hy : PermutesSeven ρ Y) (hi : Function.Injective Y)
    (ht : PermutesSeven ρ T) (hj : Function.Injective T)
    (he : ∀ i, algebraMap E M s * (1-(Y i)^2) * (1-(T i)^2) = 4*(Y i)^2*(T i)^2) :
    Projects ρ x t (curve (algebraMap E M s)) (point (algebraMap E M s)) := by
  have ha := avoids hy hi
  have hb := avoids ht hj
  let j := algebraMap E M
  have hp (i : Label) : (curve (j s)).toAffine.Nonsingular (coord (j s) (Y i))
      (ordinate (j s) (Y i) (T i)) :=
    lift_point (ha i).2.1 (hb i).1 (he i)
  refine ⟨f.project hs,coord (j s) ∘ Y,fun i => ordinate (j s) (Y i) (T i),
    coord (j s) ∘ T,hp,coord_permuted s hy,ordinate_permuted s hy ht,coord_permuted s ht,
    hx.project hs (fun i => (ha i).2.1),hr.project hs (fun i => (hb i).2.1),?_⟩
  intro i
  obtain ⟨z,h,hz⟩ := translate ((map_ne_zero_iff j j.injective).mpr hs)
    (ha i).2.1 (ha i).1 (ha i).2.2 (hb i).1 (hb i).2.1 (hp i)
  rw [hz]
  rfl

variable [CharZero k] [IsAlgClosed k] [Algebra k E] [Algebra k M] [IsScalarTower k E M]

theorem of_normal_values (hx : PermutesSeven ρ x) (hi : Function.Injective x)
    (ht : PermutesSeven ρ T) (hj : Function.Injective T)
    (hv : InvolutionValues k E x (fun i => T i^2)) :
    ∃ t, EllipticShift k ρ x t ∧ Function.Injective t ∧ crossRank k t = crossRank k T := by
  obtain ⟨a,b,c,e,d,hdet,hd,h⟩ := hv
  let f : Frame E := ⟨a,b,c,e,hdet⟩
  let j := algebraMap E M
  let Y := fractional (j a) (j b) (j c) (j e) ∘ x
  have hy : f.On x Y := by
    intro i
    exact mul_div_cancel₀ _ (h i).1
  obtain ⟨t,hr⟩ := f.reverse.act ht hj
  have hs : f.On t T := hr.reverse_eq
  obtain ⟨s,hds,hout⟩ := parameter hd
  have hm : j s ∉ Set.range (algebraMap k M) := by
    rintro ⟨u,hu⟩
    apply hout
    exact ⟨u,j.injective ((IsScalarTower.algebraMap_apply k E M u).symm.trans hu)⟩
  haveI := elliptic (constants hm).1 (constants hm).2
  have he (i) : j s * (1-(Y i)^2) * (1-(T i)^2) = 4*(Y i)^2*(T i)^2 := by
    have ha : 1-(Y i)^2 = (T i)^2 * (1-j d*(Y i)^2) :=
      (div_eq_iff (h i).2.1).mp (h i).2.2
    have hb : j s * (1-j d) = 4 := by
      simpa only [map_mul,map_sub,map_one,map_ofNat] using congrArg j hds
    linear_combination j s * ha + (Y i)^2*(T i)^2 * hb
  refine ⟨t,⟨curve s,curve (j s),inferInstance,point (j s),curve_over s,
    j_transcendental hm,point_over s,order_four (constants hm).1,
    diagram_projects (constants hout).1 hy hs (hy.permutes hx) (hy.pair.injective hi) ht hj he⟩,
    hr.pair.injective hj,?_⟩
  unfold crossRank crossField
  rw [hr.pair.normalized_eq]

end Septic.Quarter
