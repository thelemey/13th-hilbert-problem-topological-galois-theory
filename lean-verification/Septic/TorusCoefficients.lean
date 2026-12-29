import Septic.TorusEliminate
import Septic.TorusWave

/-! Записка 57. §2. Коэффициенты Pₙ принадлежат кольцу k[x₁,…,xₙ]. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

theorem subalgebra_map {M : Type} [Field M] [Algebra k M] {z : Ω}
    (j : Ω →ₐ[k] M) (h : z ∈ Algebra.adjoin k (Set.range x)) :
    j z ∈ Algebra.adjoin k (Set.range (j ∘ x)) := by
  let R := Algebra.adjoin k (Set.range (j ∘ x))
  refine Algebra.adjoin_induction (p:=fun u _ => j u ∈ R) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  · intro a
    rw [j.commutes]
    exact R.algebraMap_mem a
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  intro a b _ _ ha hb
  rw [map_mul]
  exact mul_mem ha hb

variable [CharZero Ω]
include hi hy

theorem coefficients_top (ht : generated k y = ⊤) (d : ℕ) :
    (poly y).coeff d ∈ Algebra.adjoin k (Set.range x) := by
  refine eliminate hy (poly_ring k y d) (fun i => ?_)
  let e : Bits n := fun j => if j = i then 1 else 0
  obtain ⟨σ,hσ⟩ := flips_top hi hy ht e
  exact ⟨σ,by simp [hσ,signed,e],fun j hj => by simp [hσ,signed,e,hj],
    fixed_coeff σ.toRingEquiv.toRingHom (a:=e) hσ d⟩

theorem coefficients (d : ℕ) : (poly y).coeff d ∈ Algebra.adjoin k (Set.range x) := by
  let F := generated k x
  let L := radicals k x y
  let X := algebraMap F L ∘ inside k x
  let Y := inside F y
  let j := L.val.restrictScalars k
  have hh : AlgebraicIndependent k X := AlgebraicIndependent.of_comp j hi
  have hr (i) : Y i ^ 2 = X i := Subtype.ext (hy i)
  have hc := subalgebra_map j (coefficients_top hh hr (radical_top hy k) d)
  have he : (poly Y).map j.toRingHom = poly y := poly_map j.toRingHom Y
  rw [← he,Polynomial.coeff_map]
  exact hc

theorem polynomial_over_ring :
    let A := Algebra.adjoin k (Set.range x)
    ∃ p : Polynomial A, p.map A.val.toRingHom = poly y := by
  intro A
  exact (Polynomial.lifts_iff_set_range _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
    (fun d => ⟨⟨_,coefficients hi hy d⟩,rfl⟩))

end Septic.Torus
