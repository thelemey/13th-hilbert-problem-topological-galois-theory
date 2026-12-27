import Septic.JetMatch

/-! Записка 47. Частное и сопоставление его производных
с заданной численной струёй после очистки знаменателя. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}

theorem unit_of_scalar {w : Tangent V} (he : jetMap (IsLocalRing.residue V) w = jetMap j X')
    (hn : X'.fst ≠ 0) : IsUnit w := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,← IsLocalRing.residue_ne_zero_iff_isUnit]
  exact ((congrArg TrivSqZeroExt.fst he).trans_ne ((map_ne_zero j).mpr hn))

theorem JetMatch.quotient (h : JetMatch V j d x X') (g : JetMatch V j d y Y')
    (hn : Y'.fst ≠ 0) (he : Z' * Y' = X') : JetMatch V j d (x/y) Z' := by
  have hh := g.ne_zero hn
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := g
  have hvu := unit_of_scalar hv' hn
  obtain ⟨a,ha⟩ := hvu.exists_left_inv
  refine ⟨u*a,(hvu.map (jetMap V.subtype)).mul_right_cancel ?_,
    (hvu.map (jetMap (IsLocalRing.residue V))).mul_right_cancel ?_⟩
  · rw [← map_mul,mul_assoc,ha,mul_one,hu,hv,← map_mul,div_mul_cancel₀ _ hh]
  · rw [← map_mul,mul_assoc,ha,mul_one,hu',hv',← map_mul,he]

theorem JetMatch.ofNat (n : ℕ) [n.AtLeastTwo] :
    JetMatch V j d (OfNat.ofNat n) (OfNat.ofNat n) :=
  ⟨OfNat.ofNat n,(map_ofNat _ _).trans (map_ofNat _ _).symm,
    (map_ofNat _ _).trans (map_ofNat _ _).symm⟩

theorem JetMatch.one : JetMatch V j d 1 1 :=
  ⟨1,(map_one _).trans (map_one _).symm,(map_one _).trans (map_one _).symm⟩

theorem JetMatch.zero : JetMatch V j d 0 0 :=
  ⟨0,(map_zero _).trans (map_zero _).symm,(map_zero _).trans (map_zero _).symm⟩

end Septic.Diagram
