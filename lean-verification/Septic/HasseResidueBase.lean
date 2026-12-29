import Septic.Reduction
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Max

/-! Записка 55. §7. Произвольный ранг нормирования. После деления на старший коэффициент линейная комбинация редуцируется с ненулевым коэффициентом. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}

def BaseResidue (K k : Type) [Field K] [Field k] [Algebra K M]
    (V : ValuationSubring M) [Algebra k (Resid V)] : Prop :=
  ∀ a : K, ∀ b : Resid V, Reduces V (algebraMap K M a) b →
    ∃ c : k, algebraMap k (Resid V) c = b

theorem BaseResidue.normalize (h : BaseResidue K k V) (f : ι → K) (hf : ∃ j, f j ≠ 0) :
    ∃ (i : ι) (g : ι → k), f i ≠ 0 ∧ g i = 1 ∧
      ∀ j, Reduces V (algebraMap K M (f j / f i)) (algebraMap k (Resid V) (g j)) := by
  obtain ⟨j,hj⟩ := hf
  let x (l : ι) := algebraMap K M (f l)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun l => V.valuation (x l)) ⟨j,mem_univ _⟩
  have he (l : ι) := (V.valuation_le_iff (x l) (x i)).mp (hi l (mem_univ _))
  choose a ha using he
  have hz : x i ≠ 0 := by
    intro hh
    apply (map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr hj
    exact (ha j).symm.trans (by rw [hh,mul_zero])
  have hn : f i ≠ 0 := fun hh => hz (by unfold x;rw [hh,map_zero])
  have hr (l : ι) : Reduces V (algebraMap K M (f l / f i)) (residue V (a l)) := by
    refine ⟨a l,?_,rfl⟩
    rw [map_div₀,eq_div_iff hz]
    exact ha l
  choose g hg using fun l => h _ _ (hr l)
  refine ⟨i,g,hn,?_,fun l => by rw [hg];exact hr l⟩
  apply (algebraMap k (Resid V)).injective
  rw [hg,map_one]
  have hi' := hr i
  rw [div_self hn,map_one] at hi'
  exact hi'.unique (Reduces.one V)

theorem reduces_linear {f : ι → K} {g : ι → k}
    (hu : ∀ i, Reduces V (u i) (z i))
    (hf : ∀ i, Reduces V (algebraMap K M (f i)) (algebraMap k (Resid V) (g i))) :
    Reduces V (∑ i, f i • u i) (∑ i, g i • z i) :=
  Reduces.sum univ fun i => by
    rw [Algebra.smul_def,Algebra.smul_def]
    exact (hf i).mul (hu i)

theorem normalize_sum (f : ι → K) (i : ι) (u : ι → M) :
    (∑ j, (f j / f i) • u j) = (∑ j, f j • u j) / algebraMap K M (f i) := by
  conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def,Algebra.smul_def,map_div₀,div_mul_eq_mul_div,div_eq_mul_inv]

end Septic.HasseWitt
