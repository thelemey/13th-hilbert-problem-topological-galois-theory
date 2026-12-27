import Septic.RankOne
import Mathlib.RingTheory.Polynomial.Basic

/-! Записка 47, лемма 2. Семь значений и семь первых производных
с ненулевыми весами однозначно задают многочлен степени до 13. -/
namespace Septic
open Polynomial Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {w v : Label → M}

theorem double_root_dvd {p : M[X]} {a : M} (h : p.eval a = 0)
    (hd : (derivative p).eval a = 0) : (X-C a)^2 ∣ p := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from h)
  have he : q.eval a = 0 := by
    simpa [hq,derivative_mul] using hd
  rw [hq,pow_two]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr he)

theorem hermite_kernel (hw : Function.Injective w)
    {p : M[X]} (hp : p ∈ degreeLT M 14) (ha : ∀ i, p.eval (w i) = 0)
    (hb : ∀ i, (derivative p).eval (w i) = 0) : p = 0 := by
  have hd : (∏ i, (X-C (w i))^2) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ hij => (pairwise_coprime_X_sub_C hw hij).pow
    · exact fun i _ => double_root_dvd (ha i) (hb i)
  by_contra hn
  have hh := natDegree_le_of_dvd hd hn
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow 2)] at hh
  have he : 14 ≤ p.natDegree := by simpa [natDegree_pow,Label] using hh
  rw [mem_degreeLT,degree_eq_natDegree hn,Nat.cast_lt] at hp
  omega

noncomputable def sevenJets (w v : Label → M) :
    (Fin 14 → M) →ₗ[M] (Label ⊕ Label → M) where
  toFun c := let p := ((degreeLTEquiv M 14).symm c).val
             Sum.elim (fun i => p.eval (w i)) (fun i => (derivative p).eval (w i) * v i)
  map_add' c d := by
    funext j
    cases j <;> simp [add_mul]
  map_smul' a c := by
    funext j
    cases j <;> simp [eval_smul,mul_assoc]

theorem sevenJets_bijective (hw : Function.Injective w) (hv : ∀ i, v i ≠ 0) :
    Function.Bijective (sevenJets w v) := by
  have hinj : Function.Injective (sevenJets w v) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    let p := (degreeLTEquiv M 14).symm c
    have ha (i) : p.val.eval (w i) = 0 := congrFun hc (.inl i)
    have hb (i) : (derivative p.val).eval (w i) = 0 :=
      (mul_eq_zero.mp (show _ * v i = 0 from congrFun hc (.inr i))).resolve_right (hv i)
    have hz : p = 0 := Subtype.ext (hermite_kernel hw p.property ha hb)
    exact (degreeLTEquiv M 14).symm.injective (hz.trans (map_zero _).symm)
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Label])).mp hinj⟩

end Septic
