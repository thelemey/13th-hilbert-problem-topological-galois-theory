import Septic.MotionsOrbitCoordinates

/-! Записка 61. §6. Поле отношений проективных инвариантов содержится в поле аффинного класса. -/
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

noncomputable def orbitRatios (x : Fin n → M) (p q : S) :=
  orbitValues S x q / orbitValues S x p

noncomputable def orbitField (x : Fin n → M) (p : S) :=
  adjoin k (Set.range (orbitRatios x p))

theorem orbit_natural {N : Type} [Field N] [Algebra k N] (f : M →ₐ[k] N)
    (x : Fin n → M) (p : S) : f (orbitValues S x p) = orbitValues S (f ∘ x) p := by
  have he : f.comp (aeval (R:=k) x) = aeval (R:=k) (f ∘ x) := by
    ext i
    simp
  exact DFunLike.congr_fun he p.val

theorem OrbitCoordinates.normed_ratios (h : OrbitCoordinates G i S)
    {a b : Fin n} (hx : x b ≠ x a) (p : S) :
    orbitRatios (normed x a b) p = orbitRatios x p := by
  let c := (x b-x a)⁻¹
  have he : normed x a b = fun l => c*x l + -(c*x a) := by
    funext l
    rw [normed,div_eq_inv_mul,mul_sub,sub_eq_add_neg]
  funext q
  rw [orbitRatios,he,h.affine,h.affine,mul_div_mul_left _ _
    (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hx)))]
  rfl

theorem orbit_field_le (x : Fin n → M) (p : S) : orbitField x p ≤ adjoin k (Set.range x) := by
  let D := adjoin k (Set.range x)
  let z (l) : D := ⟨x l,subset_adjoin k _ (Set.mem_range_self l)⟩
  have hm (q : S) : orbitValues S x q ∈ D := by
    rw [show orbitValues S x q = D.val (orbitValues S z q) from (orbit_natural D.val z q).symm]
    exact (orbitValues S z q).property
  apply adjoin_le_iff.mpr
  rintro _ ⟨q,rfl⟩
  exact D.div_mem (hm q) (hm p)

theorem OrbitCoordinates.field_le (h : OrbitCoordinates G i S) {a b : Fin n}
    (hx : x b ≠ x a) (p : S) : orbitField x p ≤ adjoin k (Set.range (normed x a b)) := by
  have he := orbit_field_le (normed x a b) p
  unfold orbitField at *
  rwa [h.normed_ratios hx] at he

end Septic.Motions
