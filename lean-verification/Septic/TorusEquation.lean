import Septic.TorusPrimitive
import Septic.TorusSquareClasses

/-! Записка 57. §2. Pₙ — минимальный многочлен каждого из 2ⁿ корней. Неприводимость и сепарабельность. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
open Polynomial

variable [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

include hi hy

theorem minimal {p : Polynomial (generated k x)}
    (hp : p.map (algebraMap (generated k x) Ω) = poly y) (e : Bits n) :
    p = minpoly (generated k x) (wave y e) := by
  let F := generated k x
  have hm : p.Monic := (algebraMap F Ω).injective.monic_map_iff.mpr (hp.symm ▸ poly_monic y)
  have he : aeval (wave y e) p = 0 := by
    rw [← eval_map_algebraMap,hp,poly_roots]
    exact ⟨e,rfl⟩
  have hr : IsIntegral F (wave y e) := ⟨p,hm,he⟩
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hr) hm (minpoly.dvd F _ he)
  rw [← IntermediateField.adjoin.finrank hr,primitive hi hy,degree hi hy,
    ← hm.natDegree_map (algebraMap F Ω),hp,poly_degree]

theorem equation :
    let F := generated k x
    let L := radicals k x y
    ∃ p : Polynomial F, p.map (algebraMap F Ω) = poly y ∧
      p.Monic ∧ p.natDegree = 2^n ∧ Irreducible p ∧ p.Separable ∧
      IsSplittingField F L p ∧ IsGalois F L ∧ Module.finrank F L = 2^n ∧
      ∀ z : Ω, aeval z p = 0 → p = minpoly F z ∧ F⟮z⟯ = L := by
  intro F L
  obtain ⟨p,hp,_,hs⟩ := splits_over hi hy
  have hm : p.Monic := (algebraMap F Ω).injective.monic_map_iff.mpr (hp.symm ▸ poly_monic y)
  have hr : Irreducible p := by
    have hu : IsIntegral F (wave y 0) := by
      refine ⟨p,hm,?_⟩
      rw [eval₂_eq_eval_map,hp,poly_roots]
      exact ⟨0,rfl⟩
    rw [minimal hi hy hp 0]
    exact minpoly.irreducible hu
  refine ⟨p,hp,hm,?_,hr,hr.separable,hs,(radical_galois hi hy).2,degree hi hy,?_⟩
  · rw [← hm.natDegree_map (algebraMap F Ω),hp,poly_degree]
  intro z hz
  rw [← eval_map_algebraMap,hp,poly_roots] at hz
  obtain ⟨e,rfl⟩ := hz
  exact ⟨minimal hi hy hp e,primitive hi hy e⟩

end Septic.Torus
