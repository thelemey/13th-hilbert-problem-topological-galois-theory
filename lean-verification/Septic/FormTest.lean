import Septic.CommonZero
import Septic.WedgeExpansion

/-! Записка 40, §2. Полиномиальность на каждом конечномерном
подпространстве и одновременное обнуление любого конечного набора
таких измерений. Для разных измерений разрешены разные тройки. -/
namespace Septic
open MvPolynomial

variable {k V M : Type} [Field k] [AddCommGroup V] [Module k V]
    [Field M] [Algebra k M] {m n : ℕ}

def PolynomialTest (I : V → k) : Prop :=
  I 0 = 0 ∧ ∀ (ι : Type) [Fintype ι] (v : ι → V), ∃ p : MvPolynomial ι k,
    ∀ c : ι → k, aeval c p = I (∑ i, c i • v i)

theorem linear_test (I : V →ₗ[k] k) : PolynomialTest (⇑I) := by
  refine ⟨map_zero _,fun ι _ v => ⟨∑ i, X i * C (I (v i)),?_⟩⟩
  intro c
  simp [map_sum,map_smul,smul_eq_mul]

theorem test_wedge_polynomial {I : Forms k M 3 → k} (h : PolynomialTest I)
    (v : Fin 3 → Fin n → M) :
    ∃ p : MvPolynomial (Fin n) k, ∀ c : Fin n → k,
      aeval c p = I (wedge k (fun i => ∑ j, c j • v i j)) := by
  obtain ⟨q,hq⟩ := h.2 (Fin 3 → Fin n) (fun s => wedge k (fun i => v i (s i)))
  let f (s : Fin 3 → Fin n) : MvPolynomial (Fin n) k := ∏ i, X (s i)
  refine ⟨aeval f q,fun c => ?_⟩
  have he : (aeval c).comp (aeval f) = aeval (fun s : Fin 3 → Fin n => ∏ i, c (s i)) := by
    ext s
    simp [f,map_prod]
  rw [← AlgHom.comp_apply,he,hq,wedge_expansion]

theorem simultaneous_zero [IsAlgClosed k] (hm : m < n)
    (I : Fin m → Forms k M 3 → k) (hi : ∀ i, PolynomialTest (I i))
    (v : Fin m → Fin 3 → Fin n → M) :
    ∃ c : Fin n → k, c ≠ 0 ∧ ∀ i, I i (wedge k (fun a => ∑ j, c j • v i a j)) = 0 := by
  choose p hp using fun i => test_wedge_polynomial (hi i) (v i)
  have h0 (i : Fin m) : aeval (0 : Fin n → k) (p i) = 0 := by
    rw [hp]
    have hz : wedge k (fun _ : Fin 3 => (0 : M)) = 0 := by
      refine (exteriorPower.ιMulti M 3).map_eq_zero_of_eq _ ?_ (by simp : (0 : Fin 3) ≠ 1)
      rfl
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,hz,(hi i).1]
  obtain ⟨c,hc,he⟩ := common_zero p h0 hm
  exact ⟨c,hc,fun i => (hp i c).symm.trans (he i)⟩

end Septic
