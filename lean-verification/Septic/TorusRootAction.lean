import Septic.TorusSplitting
import Septic.TorusRealize

/-! Записка 57. §4. Поле всех корней и действие группы Галуа на произвольном числе меток. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

open Polynomial

theorem point_roots (x : Fin n → Ω) (z : Ω) :
    (pointsPolynomial univ x).eval z = 0 ↔ ∃ i, z = x i := by
  simp only [pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,mem_univ,
    true_and,sub_eq_zero]

theorem points_splitting {p : Polynomial k}
    (hp : p.map (algebraMap k Ω) = pointsPolynomial univ x) (ht : generated k x = ⊤) :
    IsSplittingField k Ω p := by
  have hn : p ≠ 0 := by
    intro he
    exact (monic_prod_X_sub_C x univ).ne_zero
      (show pointsPolynomial univ x = 0 by rw [← hp,he,Polynomial.map_zero])
  have hr : p.rootSet Ω = Set.range x := by
    ext z
    rw [mem_rootSet_of_ne hn,← eval_map_algebraMap,hp,point_roots]
    exact exists_congr fun _ => eq_comm
  rw [isSplittingField_iff_intermediateField,hr]
  refine ⟨?_,ht⟩
  apply (splits_id_iff_splits _).mp
  rw [hp,pointsPolynomial]
  exact splits_prod _ fun i _ => splits_X_sub_C _

theorem root_action {p : Polynomial k}
    (hp : p.map (algebraMap k Ω) = pointsPolynomial univ x) (hi : Function.Injective x) :
    ∃ π : (Ω ≃ₐ[k] Ω) →* Equiv.Perm (Fin n), ∀ g i, g (x i) = x (π g i) := by
  have hr (g : Ω ≃ₐ[k] Ω) (i) : ∃ j, g (x i) = x j := by
    rw [← point_roots,← hp,eval_map_algebraMap]
    have hh : aeval (x i) p = 0 := by
      rw [← eval_map_algebraMap,hp,point_roots]
      exact ⟨i,rfl⟩
    change aeval (g.toAlgHom (x i)) p = 0
    rw [aeval_algHom_apply,hh,map_zero]
  choose f hf using hr
  have h (g) : Function.Injective (f g) := fun i j he => hi (g.injective
    ((hf g i).trans ((congrArg x he).trans (hf g j).symm)))
  let e (g) := Equiv.ofBijective (f g) (Finite.injective_iff_bijective.mp (h g))
  refine ⟨⟨⟨e,?_⟩,?_⟩,hf⟩
  · apply Equiv.ext
    intro i
    exact hi (hf 1 i).symm
  intro g h
  apply Equiv.ext
  intro i
  apply hi
  change x (f (g*h) i) = x (f g (f h i))
  rw [← hf,← hf,AlgEquiv.mul_apply,hf h]

theorem ordered_above [CharZero Ω] {K : IntermediateField k Ω} (h : unorderedField k x ≤ K)
    (hi : Function.Injective x) :
    let L := generated K x
    FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ π : (L ≃ₐ[K] L) →* Equiv.Perm (Fin n), ∀ g i, g (inside K x i) = inside K x (π g i) := by
  intro L
  have hp : pointsPolynomial univ x ∈ lifts (algebraMap K Ω) :=
    (lifts_iff_coeff_lifts _).mpr (fun d => ⟨⟨_,h (subset_adjoin k _ (Set.mem_range_self d))⟩,rfl⟩)
  obtain ⟨p,he⟩ := (lifts_iff_set_range _).mp hp
  have hh : p.map (algebraMap K L) = pointsPolynomial univ (inside K x) := by
    apply Polynomial.map_injective L.val.toRingHom L.val.injective
    rw [Polynomial.map_map,points_map]
    exact he
  letI := points_splitting hh (inside_top K x)
  letI := IsSplittingField.finiteDimensional L p
  letI : Normal K L := Normal.of_isSplittingField p
  exact ⟨inferInstance,⟨⟩,root_action hh (fun i j he => hi (congrArg Subtype.val he))⟩

theorem ordered_field [CharZero Ω] (k : Type) [Field k] [Algebra k Ω] {x : Fin n → Ω}
    (hi : Function.Injective x) :
    let K := unorderedField k x
    let L := generated K x
    FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ π : (L ≃ₐ[K] L) →* Equiv.Perm (Fin n), ∀ g i, g (inside K x i) = inside K x (π g i) := by
  exact ordered_above (k:=k) le_rfl hi

end Septic.Torus
