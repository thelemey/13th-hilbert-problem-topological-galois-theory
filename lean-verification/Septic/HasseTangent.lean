import Septic.HasseJacobian

/-! Записка 55. §2. Ядро якобиана в простом слое определяется скоростью параметра, в двойном слое скоростью одной из двух встретившихся меток. -/
namespace Septic.HasseWitt
open Finset Polynomial Module
open scoped Classical
variable {k : Type} [Field k] {u : Label → k} {a b : k} {p : k[X]}
    {i j : Label} {v : k × (Label → k)}

theorem tangent_at (h : jacobian p u v = 0) (i : Label) :
    v.1*p.eval (u i) + v.2 i * ∏ j ∈ univ.erase i, (u i-u j) = 0 := by
  have hh := congrArg (aeval (u i)) h
  simp only [jacobian_apply,deleted,smul_eq_C_mul,map_add,map_sum,map_prod,map_mul,
    map_sub,aeval_C,aeval_X,map_zero] at hh
  rw [sum_eq_single i] at hh
  · exact hh
  · intro j _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨hj.symm,mem_univ i⟩) (by simp),mul_zero]
  · simp

theorem simple_speed (h : jacobian p u v = 0) (ht : v.1 = 0)
    (hi : ∀ j, j ≠ i → u i ≠ u j) : v.2 i = 0 := by
  have hh := tangent_at h i
  rw [ht,zero_mul,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_right (prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hi j (mem_erase.mp hj).1))

theorem branch_speed (h : jacobian p u v = 0) (hij : i ≠ j) (he : u i = u j)
    (hp : p.eval (u i) ≠ 0) : v.1 = 0 := by
  have hh := tangent_at h i
  rw [prod_eq_zero (mem_erase.mpr ⟨hij.symm,mem_univ j⟩) (sub_eq_zero.mpr he),
    mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right hp

def FullRank (p : k[X]) (u : Label → k) : Prop :=
  finrank k (LinearMap.range (jacobian p u)) = 7 ∧ finrank k (LinearMap.ker (jacobian p u)) = 1

theorem simple_rank (hp : p.natDegree ≤ 6) (hi : Function.Injective u) :
    FullRank p u := by
  apply jacobian_rank u hp (LinearMap.fst k k (Label → k))
  intro v hv ht
  exact Prod.ext ht (funext fun i => simple_speed hv ht (fun _ hj => hi.ne hj.symm))

theorem branch_rank (hp : p.natDegree ≤ 6) (hij : i ≠ j) (he : u i = u j)
    (hn : p.eval (u i) ≠ 0)
    (hs : ∀ l, l ≠ i → l ≠ j → ∀ r, r ≠ l → u l ≠ u r) :
    FullRank p u := by
  apply jacobian_rank u hp ((LinearMap.proj i).comp (LinearMap.snd k k (Label → k)))
  intro v hv hi
  have ht := branch_speed hv hij he hn
  have hz (l) (hl : l ≠ j) : v.2 l = 0 := by
    by_cases h : l = i
    · exact h.symm ▸ (show v.2 i = 0 from hi)
    exact simple_speed hv ht (hs l h hl)
  rw [jacobian_apply,ht,zero_smul,zero_add,sum_eq_single j
    (fun l _ hl => by rw [hz l hl,zero_smul]) (by simp)] at hv
  have hj : v.2 j = 0 := (smul_eq_zero.mp hv).resolve_right (deleted_monic u j).ne_zero
  exact Prod.ext ht (funext fun l => by
    change v.2 l = 0
    rcases eq_or_ne l j with rfl|hl
    · exact hj
    exact hz _ hl)

end Septic.HasseWitt
