import Septic.FiberRatio

/-! Записка 45, §§1–2. Регулярное поле функций одной переменной
над относительным алгебраическим замыканием поля двойных отношений.
Построение обеих функций в самом поле M. -/
namespace Septic
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

noncomputable abbrev fiberBase (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  (algebraicClosure (crossField k (fun i => y i ^ 2)) M).restrictScalars k

theorem fiber_base (hm : Algebra.trdeg k M = 3)
    (hy : crossRank k (fun i => y i ^ 2) = 2) :
    let D := fiberBase k y
    Algebra.trdeg k D = 2 ∧ Algebra.trdeg D M = 1 ∧ algebraicClosure D M = ⊥ := by
  intro D
  let C := crossField k (fun i => y i ^ 2)
  let L := algebraicClosure C M
  letI : FaithfulSMul C L :=
    (faithfulSMul_iff_algebraMap_injective C L).mpr (algebraMap C L).injective
  have hd : Algebra.trdeg k D = 2 := by
    change Algebra.trdeg k L = 2
    rw [← trdeg_add_eq k C (A := L),trdeg_eq_zero (R := C),add_zero]
    exact hy
  refine ⟨hd,?_,algebraicClosure.algebraicClosure_eq_bot C M⟩
  have he := trdeg_add_eq k D (A := M)
  rw [hd,hm,add_comm] at he
  apply (Cardinal.add_right_inj_of_lt_aleph0 (Cardinal.nat_lt_aleph0 2)).mp
  norm_num
  exact he

theorem fiber_functions [CharZero k] (r : Realizes k y) (hi : Function.Injective y)
    (hm : Algebra.trdeg k M = 3) (hr : crossRank k y = 3)
    (hy : crossRank k (fun i => y i ^ 2) = 2) :
    let D := fiberBase k y
    ∃ (t : Label → M) (p q s : M), (∀ i, t i ∈ D) ∧ BranchFiber y t p q s ∧
      (Transcendental D p ∨ Transcendental D q) := by
  intro D
  obtain ⟨t,p,q,s,ht,h⟩ := branch_fiber r hi
  let C := crossField k (fun i => y i ^ 2)
  have he (i) : t i ∈ D := (algebraicClosure C M).algebraMap_mem (⟨t i,ht i⟩ : C)
  have hd : Algebra.trdeg k D = 2 := (fiber_base hm hy).1
  exact ⟨t,p,q,s,he,h,h.some_nonconstant he (by rw [hr,hd]; norm_num)⟩

end Septic
