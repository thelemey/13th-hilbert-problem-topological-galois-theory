import Septic.PriceSignedCoordinates
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! Записка 58. §9. Элементарные симметрические многочлены и общая скалярная подкрутка. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
namespace Elementary
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

noncomputable def e (x : Fin 7 → D) (n : ℕ) := (univ.val.map x).esymm n

theorem eval_e (k : Type) [Field k] [Algebra k D] (x : Fin 7 → D) (n : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.esymm (Fin 7) k n) = e x n :=
  MvPolynomial.aeval_esymm_eq_multiset_esymm _ _ _ _

theorem e_sum (x : Fin 7 → D) (n : ℕ) :
    e x n = ∑ t ∈ powersetCard n univ, ∏ i ∈ t, x i :=
  esymm_map_val _ _ _

theorem e_map (σ : D →+* D) (x : Fin 7 → D) (n : ℕ) : σ (e x n) = e (σ ∘ x) n := by
  simp only [e_sum,map_sum,map_prod,Function.comp_apply]

theorem e_perm (p : Equiv.Perm (Fin 7)) (x : Fin 7 → D) (n : ℕ) :
    e (x ∘ p) n = e x n := by
  have he : (univ : Finset (Fin 7)).map p.toEmbedding = univ := by
    ext i
    exact iff_of_true (mem_map.mpr ⟨p.symm i,mem_univ _,p.apply_symm_apply _⟩) (mem_univ i)
  have hh : univ.val.map (x ∘ p) = univ.val.map x := by
    conv_rhs => rw [← he]
    rw [Finset.map_val,Multiset.map_map]
    rfl
  rw [e,e,hh]

theorem e_twist (σ : D →+* D) (p : Equiv.Perm (Fin 7)) (c : D)
    (h : ∀ i, σ (x i) = c * x (p i)) (n : ℕ) : σ (e x n) = c^n * e x n := by
  rw [e_map,← e_perm p x,← smul_eq_mul,e,e,Multiset.pow_smul_esymm,Multiset.map_map]
  exact congrArg (fun y : Fin 7 → D => (univ.val.map y).esymm n) (funext h)

theorem e_section (hx : ∀ i, x i ∈ divisorSpace k f) (n : ℕ) :
    e x n ∈ divisorSpace k (timesDiv n f) := by
  rw [e_sum]
  apply Submodule.sum_mem
  intro t ht
  have hh := series_prod (x:=fun i : t => x i.val) (fun i => hx _)
  rw [Fintype.card_coe,(mem_powersetCard.mp ht).2] at hh
  rw [← prod_attach t x]
  exact hh

end Elementary

end Septic.Price
