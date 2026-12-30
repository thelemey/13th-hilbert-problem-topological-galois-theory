import Septic.MotionsChartDifferential

/-! Записка 61. §6. Две опорные координаты и точный образ дифференциала в аффинной карте. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}
variable {i j : Fin n} {W : Type} [AddCommGroup W] [Module M W]

noncomputable def anchors (M : Type) [Field M] (i j : Fin n) :
    (Fin n → M) →ₗ[M] M × M where
  toFun v := (v i,v j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem anchors_surj (M : Type) [Field M] (hi : i ≠ j) :
    Function.Surjective (anchors M i j) := by
  rintro ⟨a,b⟩
  refine ⟨fun l => if l = i then a else b,?_⟩
  change ((if i = i then a else b),(if j = i then a else b)) = _
  simp [hi.symm]

theorem anchors_dimension [FiniteDimensional M W] {A : W →ₗ[M] (Fin n → M)}
    (hi : i ≠ j) (ha : Function.Surjective A) :
    finrank M (LinearMap.ker ((anchors M i j).comp A)) = finrank M W - 2 := by
  have he := ((anchors M i j).comp A).finrank_range_add_finrank_ker
  have hh : Function.Surjective ((anchors M i j).comp A) := (anchors_surj M hi).comp ha
  rw [LinearMap.range_eq_top.mpr hh,finrank_top,finrank_prod,finrank_self] at he
  omega

noncomputable abbrev sliceMap (A : W →ₗ[M] (Fin n → M)) (x : Fin n → M) (i j : Fin n) :=
  ((chartDifferential x i j).comp A).comp (LinearMap.ker ((anchors M i j).comp A)).subtype

theorem pinned_range {A : W →ₗ[M] (Fin n → M)} (ha : Function.Surjective A) (hj : x j ≠ x i) :
    LinearMap.range (sliceMap A x i j) = LinearMap.ker (anchors M i j) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (chartDifferential x i j (A u.val) i,chartDifferential x i j (A u.val) j) = (0,0)
    rw [chart_differential,chart_differential]
    simp [mul_comm]
  intro v hv
  change (v i,v j) = (0,0) at hv
  obtain ⟨hi,hj'⟩ := Prod.mk.inj hv
  obtain ⟨u,hu⟩ := ha ((x j - x i) • v)
  have he : u ∈ LinearMap.ker ((anchors M i j).comp A) := by
    change (A u i,A u j) = (0,0)
    rw [hu,Pi.smul_apply,Pi.smul_apply,hi,hj',smul_zero]
  refine ⟨⟨u,he⟩,?_⟩
  change chartDifferential x i j (A u) = v
  rw [hu]
  funext l
  simp only [chartDifferential,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
    hi,hj',mul_zero,sub_zero,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hj)]

end Septic.Motions
