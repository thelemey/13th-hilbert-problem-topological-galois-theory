import Septic.RadicalSubstitution

/-! Записка 43, §6. Продолжение автоморфизма меньшего поля
на радикальное расширение с заданными образами радикалов. -/
namespace Septic
open Module

variable {ι E F M N : Type} [Field E] [Field F] [Field M] [Field N] [Algebra F M]
    [Fintype ι] [CharZero F] [FiniteDimensional F M] {a : ι → F} {x : ι → M}
    (h : IndependentSquares a) (hx : ∀ i, x i ^ 2 = algebraMap F M (a i))
    (hn : finrank F M = 2 ^ Fintype.card ι)

include h hx hn in
theorem radical_hom (φ : F →+* N) {y : ι → N} (hy : ∀ i, y i ^ 2 = φ (a i)) :
    ∃ f : M →+* N, (∀ z : F, f (algebraMap F M z) = φ z) ∧ ∀ i, f (x i) = y i := by
  letI : Algebra F N := φ.toAlgebra
  obtain ⟨f,hf⟩ := radical_substitution h hx hn (y := y) hy
  exact ⟨f.toRingHom,f.commutes,hf⟩

variable [Algebra E M]

include h hx hn in
theorem radical_ext {σ τ : M ≃ₐ[E] M} (hs : ∀ z : F, σ (algebraMap F M z) =
    τ (algebraMap F M z)) (he : ∀ i, σ (x i) = τ (x i)) : σ = τ := by
  classical
  obtain ⟨B,hB⟩ := radical_basis h hx hn
  apply AlgEquiv.ext
  intro z
  rw [← B.sum_repr z,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,map_mul,map_mul,hs,hB,radicalProducts,map_prod,map_prod]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => he j)

include h hx hn in
theorem radical_lift [Algebra E F] [IsScalarTower E F M] [FiniteDimensional E F]
    (σ : F ≃ₐ[E] F) {y : ι → M} (hy : ∀ i, y i ^ 2 = algebraMap F M (σ (a i))) :
    ∃ τ : M ≃ₐ[E] M, (∀ z : F, τ (algebraMap F M z) = algebraMap F M (σ z)) ∧
      ∀ i, τ (x i) = y i := by
  letI := FiniteDimensional.trans E F M
  obtain ⟨f,hf,hy'⟩ := radical_hom h hx hn ((algebraMap F M).comp σ.toRingEquiv.toRingHom)
    (y := y) hy
  have he (z : E) : f (algebraMap E M z) = algebraMap E M z := by
    rw [IsScalarTower.algebraMap_apply E F M,hf]
    exact congrArg (algebraMap F M) (σ.commutes z)
  let g : M →ₐ[E] M := { f with commutes' := he }
  exact ⟨AlgEquiv.ofBijective g g.bijective,hf,hy'⟩

end Septic
