import Septic.CostCycles

/-! Записка 60. §3. Ядро проекции на хвост произведения и его явные образующие. -/
namespace Septic.Cost
open Finset Subgroup
open scoped Classical
variable {A : Type} [CommGroup A] [Finite A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {q d n : ℕ} {m l : ι → ℕ} {S : Finset ι}

def dropCycles (m : ι → ℕ) (S : Finset ι) :
    Cycles m →* Cycles (fun i : ↥(Sᶜ) => m i.val) where
  toFun a i := a i.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem drop_surjective (m : ι → ℕ) (S : Finset ι) :
    Function.Surjective (dropCycles m S) := by
  intro b
  refine ⟨fun i => if h : i ∈ Sᶜ then b ⟨i,h⟩ else 1,?_⟩
  funext i
  exact dif_pos i.property

omit [Finite A] in
theorem drop_index (e : A ≃* Cycles m) (S : Finset ι) :
    ((dropCycles m S).comp e.toMonoidHom).ker.index = ∏ i ∈ Sᶜ, m i := by
  let f := (dropCycles m S).comp e.toMonoidHom
  have hf : Function.Surjective f := (drop_surjective m S).comp e.surjective
  rw [Subgroup.index_ker,f.range_eq_top_of_surjective hf,Subgroup.card_top,cycles_card]
  exact prod_attach _ m

open scoped Classical in
noncomputable def axis (m : ι → ℕ) (i : ι) : Cycles m := fun j =>
  if j = i then Multiplicative.ofAdd 1 else 1

omit [Fintype ι] in
theorem cycle_expand [∀ i, NeZero (m i)] (a : Cycles m)
    (h : ∀ i ∉ S, a i = 1) :
    (∏ i ∈ S, axis m i ^ (a i).toAdd.val) = a := by
  funext j
  rw [prod_apply]
  by_cases hj : j ∈ S
  · rw [prod_eq_single_of_mem j hj]
    · rw [Pi.pow_apply,axis,if_pos rfl]
      apply Multiplicative.toAdd.injective
      change (a j).toAdd.val • (1 : ZMod (m j)) = _
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    intro i _ hi
    rw [Pi.pow_apply,axis,if_neg (Ne.symm hi),one_pow]
  rw [h j hj]
  apply prod_eq_one
  intro i hi
  rw [Pi.pow_apply,axis,if_neg (show j ≠ i by rintro rfl;contradiction),one_pow]

theorem drop_rank [∀ i, NeZero (m i)] (e : A ≃* Cycles m) (S : Finset ι) :
    Group.rank ((dropCycles m S).comp e.toMonoidHom).ker ≤ S.card := by
  let T := S.image (fun i => e.symm (axis m i))
  let f := (dropCycles m S).comp e.toMonoidHom
  have hh : f.ker = Subgroup.closure (T : Set A) := by
    refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
    · intro a ha
      have he : dropCycles m S (e a) = 1 := ha
      have hn (i) (hi : i ∉ S) : e a i = 1 := congrFun he ⟨i,mem_compl.mpr hi⟩
      have hc := congrArg e.symm (cycle_expand (e a) hn)
      rw [map_prod,e.symm_apply_apply] at hc
      rw [← hc]
      refine Subgroup.prod_mem _ fun i hi => ?_
      rw [map_pow]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure (mem_image_of_mem _ hi)) _
    rintro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    change dropCycles m S (e (e.symm (axis m i))) = 1
    rw [e.apply_symm_apply]
    funext j
    exact if_neg (show j.val ≠ i by rintro rfl;exact mem_compl.mp j.property hi)
  exact (Subgroup.rank_congr hh).trans_le ((rank_closure_finset_le_card T).trans card_image_le)

end Septic.Cost
