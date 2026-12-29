import Septic.NinetyAvoid

/-! Записка 52. Независимость вложений позволяет разделить слагаемые усреднения в любом линейном условии. -/
namespace Septic.Ninety
open Finset Module
open scoped Classical
variable {P K N ι : Type} [Field P] [Field K] [Field N] [Algebra K N] [Fintype ι]

theorem separate (τ : ι → P →+* K) (hi : Function.Injective τ) (u : ι → N)
    (V : Submodule K N) (h : ∀ t : P, ∑ i, τ i t • u i ∈ V) (i : ι) : u i ∈ V := by
  by_contra hn
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have ht : LinearIndependent K (fun i => (τ i : P → K)) :=
    (linearIndependent_monoidHom P K).comp (fun i => (τ i).toMonoidHom)
      (fun _ _ h' => hi (RingHom.ext fun x => DFunLike.congr_fun h' x))
  apply hf
  apply Fintype.linearIndependent_iff.mp ht (fun i => f (u i)) _ i
  funext t
  have hh : f (∑ i, τ i t • u i) ∈ V.map f := Submodule.mem_map_of_mem (h t)
  rw [he,Submodule.mem_bot,map_sum] at hh
  rw [Finset.sum_apply]
  simpa only [map_smul,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_comm] using hh

open Pic
open scoped WithZero
variable {l : K} {s : N} {D : Layers l s} {q : Place K N}

noncomputable def vanishing (D : Layers l s) (q : Place K N) : Submodule K N where
  carrier := {x | q.val x < WithZero.exp (D.coeff q.val)}
  zero_mem' := by
    change q.val 0 < _
    rw [map_zero]
    exact lt_of_le_of_ne zero_le' WithZero.exp_ne_zero.symm
  add_mem' := fun hx hy => q.val.map_add_lt hx hy
  smul_mem' a x hx := by
    change q.val (a • x) < _
    rw [Algebra.smul_def,map_mul]
    exact (mul_le_of_le_one_left zero_le' (q.property.2 _)).trans_lt hx

theorem separate_section (τ : ι → P →+* K) (hi : Function.Injective τ) (u : ι → N)
    (hu : ∀ i, u i ∈ D.sections) (i : ι) (h : Reaches D q (u i)) :
    ∃ t : P, Reaches D q (∑ r, τ r t • u r) := by
  by_contra! hn
  have hh (t : P) : ∑ r, τ r t • u r ∈ vanishing D q := by
    have hm : ∑ r, τ r t • u r ∈ D.sections :=
      D.sections.sum_mem (fun r _ => D.sections.smul_mem _ (hu r))
    exact lt_of_le_of_ne (hm q) (hn t)
  have he : q.val (u i) < WithZero.exp (D.coeff q.val) :=
    separate τ hi u _ hh i
  exact he.ne h

end Septic.Ninety
