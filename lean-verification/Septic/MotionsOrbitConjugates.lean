import Septic.MotionsOrbitRatios

/-! Записка 61. §6. Действие автоморфизмов над полем отношений на нормированной конфигурации. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]
variable {S : Finset (MvPolynomial (Fin n) k)}
open IntermediateField
variable {p : S}

theorem SameOrbit.normed_image (h : SameOrbit G x y) (a b : Fin n) :
    ∃ g : G, normed y a b = normed (x ∘ g.val) a b := by
  obtain ⟨g,c,u,hc,he⟩ := h
  have hh (l) : y l = c*x ((g⁻¹:G).val l)+u := by
    have hu := he (g.val.symm l)
    rw [Equiv.apply_symm_apply] at hu
    exact hu
  refine ⟨g⁻¹,funext fun l => ?_⟩
  simp only [normed,hh,add_sub_add_right_eq_sub,← mul_sub,mul_div_mul_left _ _ hc,Function.comp_apply]

theorem OrbitCoordinates.conjugate [Infinite k] [Infinite M] (h : OrbitCoordinates G i S)
    (hx : Varies x) (hp : orbitValues S x p ≠ 0) (σ : M ≃ₐ[orbitField x p] M) :
    SameOrbit G x (σ ∘ x) := by
  let D := orbitField x p
  let f := (σ.restrictScalars k).toAlgHom
  have hy : Varies (σ ∘ x) := by
    obtain ⟨a,b,he⟩ := hx
    exact ⟨a,b,σ.injective.ne he⟩
  have hn : orbitValues S (σ ∘ x) p ≠ 0 := by
    rw [show orbitValues S (σ ∘ x) p = f (orbitValues S x p) from (orbit_natural f x p).symm]
    exact (map_ne_zero _).mpr hp
  apply (h.separate hx hy).mp
  refine ⟨_,div_ne_zero hn hp,fun q => ?_⟩
  have he : f (orbitRatios x p q) = orbitRatios x p q :=
    σ.commutes (⟨_,subset_adjoin k _ (Set.mem_range_self q)⟩ : D)
  rw [orbitRatios,map_div₀,orbit_natural,orbit_natural] at he
  change orbitValues S (σ ∘ x) q / orbitValues S (σ ∘ x) p = _ at he
  rw [div_eq_div_iff hn hp] at he
  rw [div_mul_eq_mul_div,eq_div_iff hp,he,mul_comm]

theorem OrbitCoordinates.normed_conjugates [Infinite k] [Infinite M]
    (h : OrbitCoordinates G i S) {a b : Fin n} (hx : x b ≠ x a) (hp : orbitValues S x p ≠ 0)
    (σ : M ≃ₐ[orbitField x p] M) :
    σ ∘ normed x a b ∈ Set.range (fun g : G => normed (x ∘ g.val) a b) := by
  obtain ⟨g,hg⟩ := (h.conjugate ⟨a,b,hx⟩ hp σ).normed_image a b
  exact ⟨g,hg.symm.trans (by funext l; simp [normed])⟩

end Septic.Motions
