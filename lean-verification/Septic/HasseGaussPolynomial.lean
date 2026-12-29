import Septic.HasseResidueLifts
import Septic.GeneratorFamily

/-! Записка 55. §6. Остаток многочлена после нормировки максимальным коэффициентом при трансцендентном остатке аргумента. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}
open IntermediateField Module Polynomial
open scoped IntermediateField
variable {x : M} {t : Resid V} (h : BaseResidue K k V)
    (hx : Reduces V x t) (ht : Transcendental k t)

include h hx ht

theorem BaseResidue.gauss_polynomial (p : K[X]) (hp : aeval x p ≠ 0) :
    ∃ (c : K) (a : Resid V), c ≠ 0 ∧ a ≠ 0 ∧ a ∈ k⟮t⟯ ∧
      Reduces V (aeval x p / algebraMap K M c) a := by
  let n := p.natDegree + 1
  let f (i : Fin n) := p.coeff i.val
  have he : aeval x p = ∑ i : Fin n, f i • x^i.val := by
    rw [aeval_eq_sum_range' (show p.natDegree < n from Nat.lt_succ_self _),
      ← Fin.sum_univ_eq_sum_range]
  have hf : ∃ i, f i ≠ 0 := by
    by_contra! hz
    exact hp (by rw [he];simp [hz])
  obtain ⟨i,g,hi,hg,hr,_⟩ :=
    h.leading (u:=fun j : Fin n => x^j.val) (fun j => hx.pow j.val) (powers_independent ht n) f hf
  refine ⟨f i,_,hi,hg,?_,by rw [he];exact hr⟩
  apply sum_mem
  intro j _
  rw [Algebra.smul_def]
  exact mul_mem (k⟮t⟯.algebraMap_mem _) (pow_mem (mem_adjoin_simple_self _ _) _)

theorem BaseResidue.gauss_ratio (y : M) (hy : y ∈ K⟮x⟯) (hn : y ≠ 0) :
    ∃ (c : K) (a : Resid V), c ≠ 0 ∧ a ≠ 0 ∧ a ∈ k⟮t⟯ ∧
      Reduces V (y / algebraMap K M c) a := by
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff K y).mp hy
  obtain ⟨c,a,hc,ha,ha',hr⟩ := h.gauss_polynomial hx ht p
    (by intro hp;exact hn (by rw [hp,zero_div]))
  obtain ⟨d,b,hd,hb,hb',hs⟩ := h.gauss_polynomial hx ht q
    (by intro hq;exact hn (by rw [hq,div_zero]))
  refine ⟨c/d,a/b,div_ne_zero hc hd,div_ne_zero ha hb,div_mem ha' hb',?_⟩
  rw [map_div₀,div_div_div_comm]
  exact hr.div hs hb

end Septic.HasseWitt
