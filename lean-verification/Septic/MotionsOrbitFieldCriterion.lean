import Septic.MotionsOrbitDegree
import Septic.AmbientFixed

/-! Записка 61. §6. Критерий принадлежности полю проективного образа через сохранение орбиты. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}
variable {B : Finset (MvPolynomial T k)} {p : T}
open IntermediateField

theorem fixes_orbit_field (σ : M ≃ₐ[k] M)
    (hu : ∃ c : M, c ≠ 0 ∧ ∀ t : T, orbitValues T (σ ∘ x) t = c * orbitValues T x t)
    {z : M} (hz : z ∈ orbitField x p) : σ z = z := by
  obtain ⟨c,hc,he⟩ := hu
  unfold orbitField at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem l hl =>
    obtain ⟨t,rfl⟩ := hl
    have hh (q : T) : σ (orbitValues T x q) = c * orbitValues T x q :=
      (orbit_natural σ.toAlgHom x q).trans (he q)
    rw [orbitRatios,map_div₀,hh,hh,mul_div_mul_left _ _ hc]
  | algebraMap a => exact σ.commutes a
  | add _ _ _ _ h1 h2 => rw [map_add,h1,h2]
  | inv _ _ h1 => rw [map_inv₀,h1]
  | mul _ _ _ _ h1 h2 => rw [map_mul,h1,h2]

theorem conjugate_values (hp : orbitValues T x p ≠ 0) (σ : M ≃ₐ[orbitField x p] M) :
    ∃ c : M, c ≠ 0 ∧ ∀ t : T, orbitValues T (σ ∘ x) t = c * orbitValues T x t := by
  let D := orbitField x p
  let f := (σ.restrictScalars k).toAlgHom
  have hn : orbitValues T (σ ∘ x) p ≠ 0 := by
    rw [show orbitValues T (σ ∘ x) p = f (orbitValues T x p) from (orbit_natural f x p).symm]
    exact (map_ne_zero _).mpr hp
  refine ⟨_,div_ne_zero hn hp,fun q => ?_⟩
  have he : f (orbitRatios x p q) = orbitRatios x p q :=
    σ.commutes (⟨_,subset_adjoin k _ (Set.mem_range_self q)⟩ : D)
  rw [orbitRatios,map_div₀,orbit_natural,orbit_natural] at he
  change orbitValues T (σ ∘ x) q / orbitValues T (σ ∘ x) p = _ at he
  rw [div_eq_div_iff hn hp] at he
  rw [div_mul_eq_mul_div,eq_div_iff hp,he,mul_comm]

theorem orbit_field_criterion [IsAlgClosed M] [CharZero M]
    (hs : ∀ y : Fin n → M, Varies y →
      ((∃ c : M, c ≠ 0 ∧ ∀ q : T, orbitValues T y q = c * orbitValues T x q) ↔
        SameOrbit G x y))
    (hx : Varies x) (hp : orbitValues T x p ≠ 0) (z : M) :
    z ∈ orbitField x p ↔ ∀ σ : M ≃ₐ[k] M, SameOrbit G x (σ ∘ x) → σ z = z := by
  have hv (σ : M ≃ₐ[k] M) : Varies (σ ∘ x) := by
    obtain ⟨l,m,h⟩ := hx
    exact ⟨l,m,σ.injective.ne h⟩
  constructor
  · intro hz σ he
    exact fixes_orbit_field σ ((hs _ (hv σ)).mpr he) hz
  intro hf
  apply Descent.fixed_over
  intro σ
  exact hf (σ.restrictScalars k)
    ((hs _ (hv (σ.restrictScalars k))).mp (conjugate_values hp σ))

end Septic.Motions
