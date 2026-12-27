import Septic.PlaneKernel
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Записка 41, лемма 5. Две независимые билинейные связи
между тройками (1,x,x²) и (1,y,y²). -/
namespace Septic
open Module Submodule

abbrev Mat3 (E : Type) := Matrix (Fin 3) (Fin 3) E

variable {E A : Type} [Field E] [Field A] [Algebra E A]

noncomputable def relationMap (E : Type) [Field E] [Algebra E A] (x y : A) :
    Mat3 E →ₗ[E] A where
  toFun U := ∑ i, ∑ j, U i j • (x^i.val * y^j.val)
  map_add' U V := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t U := by
    simp only [RingHom.id_apply,Matrix.smul_apply,Finset.smul_sum,smul_assoc]

theorem relation_dim [FiniteDimensional E A] (ha : finrank E A = 7) (x y : A) :
    2 ≤ finrank E (LinearMap.ker (relationMap E x y)) := by
  let J := relationMap E x y
  have he := J.finrank_range_add_finrank_ker
  have hd := (LinearMap.range J).finrank_le
  rw [ha] at hd
  rw [finrank_matrix,Fintype.card_fin,finrank_self] at he
  change 2 ≤ finrank E (LinearMap.ker J)
  omega

theorem relation_pencil [FiniteDimensional E A] (ha : finrank E A = 7) (x y : A) :
    ∃ U V : Mat3 E, V ≠ 0 ∧ U ∉ (E ∙ V) ∧ relationMap E x y U = 0 ∧ relationMap E x y V = 0 := by
  let T := LinearMap.ker (relationMap E x y)
  have ht : 2 ≤ finrank E T := relation_dim ha x y
  have hn : T ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at ht
    omega
  obtain ⟨V,hv,hv'⟩ := T.ne_bot_iff.mp hn
  have hs : ¬T ≤ (E ∙ V) := by
    intro hl
    have hh := Submodule.finrank_mono hl
    rw [finrank_span_singleton hv'] at hh
    omega
  obtain ⟨U,hu,hu'⟩ := Set.not_subset.mp (show ¬(T : Set (Mat3 E)) ⊆ ↑(E ∙ V) from hs)
  exact ⟨U,V,hv',hu',hu,hv⟩

theorem relation_map {B : Type} [Field B] [Algebra E B] [Algebra A B] [IsScalarTower E A B]
    {x y : A} {U : Mat3 E} (hu : relationMap E x y U = 0) :
    relationMap B (algebraMap A B x) (algebraMap A B y) ((algebraMap E B).mapMatrix U) = 0 := by
  have he := congrArg (algebraMap A B) hu
  change (algebraMap A B) (∑ i, ∑ j, U i j • (x^i.val * y^j.val)) = _ at he
  simp only [map_sum,Algebra.smul_def,map_mul,map_pow,← IsScalarTower.algebraMap_apply E A B,
    map_zero] at he
  change (∑ i, ∑ j, algebraMap E B (U i j) •
    ((algebraMap A B x)^i.val * (algebraMap A B y)^j.val)) = 0
  simpa only [smul_eq_mul] using he

end Septic
