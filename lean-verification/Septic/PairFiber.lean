import Septic.CurveChoice
import Septic.TwoParameters
import Septic.CrossRank

/-! Записка 49, §§5–7. Относительные константы после фиксации двух
модулей. Над ними по-прежнему движутся третья независимая функция
и хотя бы одно нормированное двойное отношение семёрки ранга три. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q r : M} {x : Label → M}

noncomputable abbrev pairBase (k : Type) [Field k] [Algebra k M] (p q : M) :=
  (algebraicClosure k⟮p,q⟯ M).restrictScalars k

theorem pair_dimension (hi : AlgebraicIndependent k ![p,q]) :
    Algebra.trdeg k (pairBase k p q) = 2 := by
  let B := k⟮p,q⟯
  have he : Set.range ![p,q] = {p,q} := by ext z; simp [or_comm,eq_comm]
  have hl (i) : ![p,q] i ∈ B := subset_adjoin k _ (he ▸ Set.mem_range_self i)
  let t : Fin 2 → B := fun i => ⟨_,hl i⟩
  have ht : AlgebraicIndependent k t := AlgebraicIndependent.of_comp B.val hi
  change Algebra.trdeg k (algebraicClosure B M) = 2
  rw [Curve.closure_dimension]
  refine le_antisymm ?_ (by simpa using ht.cardinalMk_le_trdeg)
  have hu := trdeg_generators k ![p,q]
  rw [he] at hu
  simpa using hu

theorem pair_fiber (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3) :
    let D := pairBase k p q
    Algebra.trdeg k D = 2 ∧ Algebra.trdeg D M = 1 ∧ algebraicClosure D M = ⊥ := by
  intro D
  have hd := pair_dimension hi
  refine ⟨hd,?_,algebraicClosure.algebraicClosure_eq_bot k⟮p,q⟯ M⟩
  have he := trdeg_add_eq k D (A := M)
  rw [show Algebra.trdeg k D = 2 from hd,hm,add_comm] at he
  apply (Cardinal.add_right_inj_of_lt_aleph0 (Cardinal.nat_lt_aleph0 2)).mp
  norm_num
  exact he

theorem pair_moving (hi : AlgebraicIndependent k ![p,q,r]) :
    Transcendental (pairBase k p q) r := by
  have hh := hi.transcendental_adjoin (s := {0,1}) (i := 2) (by simp)
  rw [Set.image_insert_eq,Set.image_singleton] at hh
  have ht : Transcendental k⟮p,q⟯ r := IntermediateField.transcendental_adjoin_iff.mpr hh
  exact ht.extendScalars (algebraicClosure k⟮p,q⟯ M)

theorem cross_moving (D : IntermediateField k M) (hd : Algebra.trdeg k D = 2)
    (hx : crossRank k x = 3) : ∃ i, Transcendental D (normalized x i) := by
  by_contra! h
  let B := (algebraicClosure D M).restrictScalars k
  have hb : Algebra.trdeg k B = 2 := (Curve.closure_dimension k (C := D) (E := M)).trans hd
  have hl : crossField k x ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact mem_algebraicClosure_iff.mpr (not_not.mp (h i))
  have hs : crossRank k x ≤ Algebra.trdeg k B :=
    trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
  rw [hx,hb] at hs
  norm_num at hs

end Septic
