import Septic.Wedge
import Septic.FractionDerivation
import Septic.AlgebraicDerivation
import Mathlib.Algebra.MvPolynomial.Derivation

/-! Записки 39–42. Дифференциальный критерий алгебраической зависимости
в характеристике нуль для произвольных конечных наборов. -/
namespace Septic
open IntermediateField MvPolynomial

variable {k M : Type} [Field k] [Field M] [Algebra k M] {ι : Type}

/-- Prescribe arbitrary polynomial derivatives of the independent generators
on the rational function field they generate. -/
theorem derive_rational {x : ι → M} (h : AlgebraicIndependent k x)
    (v : ι → MvPolynomial ι k) :
    let F := adjoin k (Set.range x)
    ∃ d : Derivation k F F, ∀ i, F.val (d ⟨x i,subset_adjoin k _ (Set.mem_range_self i)⟩) =
      aeval x (v i) := by
  intro F
  let y : ι → F := fun i => ⟨x i,subset_adjoin k _ (Set.mem_range_self i)⟩
  let f : MvPolynomial ι k →ₐ[k] F := aeval y
  have hf : Function.Injective f :=
    algebraicIndependent_iff_injective_aeval.mp
      (AlgebraicIndependent.of_comp F.val (x := y) h)
  have hc : F.val.comp f = aeval x := by
    ext i
    simp [f,y]
  have hev (p : MvPolynomial ι k) : F.val (f p) = aeval x p := DFunLike.congr_fun hc p
  have sur (z : F) : ∃ p q, z = f p / f q := by
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_range_iff k x z.val).mp z.property
    refine ⟨p,q,F.val.injective ?_⟩
    rw [map_div₀]
    change (z : M) = F.val (f p) / F.val (f q)
    rw [hev,hev]
    exact hpq
  obtain ⟨d,hd⟩ := Fraction.extend f (mkDerivation k v) hf sur
  refine ⟨d,fun i => ?_⟩
  have hi := hd (X i)
  rw [mkDerivation_X, show f (X i) = y i from aeval_X _ _] at hi
  exact (congrArg F.val hi).trans (hev _)

/-- The coordinate derivations of a transcendence basis extend over the
entire ambient field, even when the remaining extension is infinite. -/
theorem derive_basis [CharZero M] {x : ι → M} (h : IsTranscendenceBasis k x)
    (v : ι → k) : ∃ d : Derivation k M M, ∀ i, d (x i) = algebraMap k M (v i) := by
  let F := adjoin k (Set.range x)
  haveI : Algebra.IsAlgebraic F M := h.isAlgebraic_field
  obtain ⟨δ,hδ⟩ := derive_rational h.1 (fun i => C (v i))
  obtain ⟨d,hd⟩ := extend_algebraic (M := M) δ
  refine ⟨d,fun i => ?_⟩
  have he := hd (⟨x i,subset_adjoin k _ (Set.mem_range_self i)⟩ : F)
  exact he.trans ((hδ i).trans (aeval_C _ _))

theorem coordinates_of_independent [CharZero M] {n : ℕ} {y : Fin n → M}
    (hy : AlgebraicIndependent k y) : Coordinates k y := by
  classical
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset hy.to_subtype_range
  have h (j : Fin n) : ∃ d : Derivation k M M, ∀ i, d (y i) = if i = j then 1 else 0 := by
    obtain ⟨d,hd⟩ := derive_basis hb (fun z => if (z : M) = y j then 1 else 0)
    refine ⟨d,fun i => ?_⟩
    simpa only [hy.injective.eq_iff, apply_ite (algebraMap k M), map_one, map_zero]
      using hd ⟨y i,ht (Set.mem_range_self i)⟩
  choose d hd using h
  exact ⟨d, fun i j => hd j i⟩

theorem wedge_ne_iff_independent [CharZero M] (k : Type) [Field k] [Algebra k M]
    {n : ℕ} (y : Fin n → M) : wedge k y ≠ 0 ↔ AlgebraicIndependent k y :=
  (wedge_ne_iff_coordinates k y).trans
    ⟨independent_of_coordinates, coordinates_of_independent⟩

theorem wedge_zero_iff_dependent [CharZero M] (k : Type) [Field k] [Algebra k M]
    {n : ℕ} (y : Fin n → M) : wedge k y = 0 ↔ ¬ AlgebraicIndependent k y := by
  rw [← wedge_ne_iff_independent, not_ne_iff]

end Septic
