import Septic.TowerDirections

/-! Записка 42, §7. Линейное отображение (5) и последствия
его инъективности для двух произвольных параметров. -/
namespace Septic
open IntermediateField

variable {k E P : Type} [Field k] [Field E] [Field P]
    [Algebra k E] [Algebra E P] [Algebra k P] [IsScalarTower k E P]
    [CharZero E] [Algebra.IsAlgebraic E P]

noncomputable def prolong (P : Type) [Field P] [Algebra k P] [Algebra E P]
    [IsScalarTower k E P] [Algebra.IsAlgebraic E P] (δ : Derivation k E E) :=
  (unique_extension (M := P) δ).exists.choose

theorem prolong_spec (δ : Derivation k E E) : ExtendsDerivation δ (prolong P δ) :=
  (unique_extension (M := P) δ).exists.choose_spec

noncomputable def derivativeEval (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra k P] [Algebra E P] [IsScalarTower k E P] [CharZero E]
    [Algebra.IsAlgebraic E P] (u : P) : Derivation k E E →ₗ[E] P where
  toFun δ := prolong P δ u
  map_add' δ η := by
    have hh : ExtendsDerivation (δ + η) (prolong P δ + prolong P η) := by
      intro a
      rw [Derivation.add_apply,prolong_spec δ a,prolong_spec η a,Derivation.add_apply,map_add]
    rw [(unique_extension (M := P) _).unique (prolong_spec _) hh,Derivation.add_apply]
  map_smul' a δ := by
    have hh := (prolong_spec (P := P) δ).smul a
    change prolong P (a • δ) u = a • prolong P δ u
    rw [(unique_extension (M := P) _).unique (prolong_spec _) hh,Derivation.smul_apply,
      smul_eq_mul,Algebra.smul_def]

variable {u : P}

theorem derivative_nonzero (hi : Function.Injective (derivativeEval k E u))
    {δ : Derivation k E E} (hn : δ ≠ 0) : prolong P δ u ≠ 0 :=
  fun h => hn (hi (h.trans (map_zero (derivativeEval k E u)).symm))

theorem avoids_small_field (hi : Function.Injective (derivativeEval k E u))
    (S : IntermediateField k E) (hs : Algebra.trdeg k S < Algebra.trdeg k E) :
    Transcendental S u := by
  obtain ⟨δ,hn,hδ⟩ := exists_direction S hs
  intro ha
  apply derivative_nonzero hi hn
  apply kills_algebraic _ _ ha
  intro a
  rw [IsScalarTower.algebraMap_apply S E P,prolong_spec δ _,hδ (algebraMap S E a) a.property,map_zero]

theorem wedge_of_direction [CharZero P] {x y : P} (d : Derivation k P P)
    (hu : d u ≠ 0) (hx : d x = 0) (hy : d y = 0) (h : AlgebraicIndependent k ![x,y]) :
    wedge k ![u,x,y] ≠ 0 := by
  obtain ⟨v,hv⟩ := coordinates_of_independent h
  have hh : v 0 x = 1 ∧ v 1 x = 0 ∧ v 0 y = 0 ∧ v 1 y = 1 := by
    simpa using And.intro (hv 0 0) (And.intro (hv 0 1) (And.intro (hv 1 0) (hv 1 1)))
  intro he
  have hd := wedge_det ![d,v 0,v 1] ![u,x,y]
  rw [he,map_zero,Matrix.det_fin_three] at hd
  simp [hx,hy,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2] at hd
  exact hu hd.symm

theorem independent_pair_wedge [CharZero P] (hi : Function.Injective (derivativeEval k E u))
    (ht : Algebra.trdeg k E = 3) {t h : E} (ha : AlgebraicIndependent k ![t,h]) :
    wedge k ![u,algebraMap E P t,algebraMap E P h] ≠ 0 := by
  have hle := trdeg_generators k ![t,h]
  rw [Cardinal.mk_fin] at hle
  obtain ⟨δ,hn,hδ⟩ := exists_direction (adjoin k (Set.range ![t,h]))
    (hle.trans_lt (by rw [ht]; norm_num))
  have hz (i : Fin 2) : prolong P δ (algebraMap E P (![t,h] i)) = 0 := by
    rw [prolong_spec δ _,hδ _ (subset_adjoin k _ (Set.mem_range_self i)),map_zero]
  apply wedge_of_direction _ (derivative_nonzero hi hn) (hz 0) (hz 1)
  have he : ![algebraMap E P t,algebraMap E P h] = (IsScalarTower.toAlgHom k E P) ∘ ![t,h] := by
    funext i
    fin_cases i <;> rfl
  change AlgebraicIndependent k ![algebraMap E P t,algebraMap E P h]
  rw [he]
  exact ha.map' (f := IsScalarTower.toAlgHom k E P) (algebraMap E P).injective

end Septic
