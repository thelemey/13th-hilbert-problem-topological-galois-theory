import Septic.PrimeSpecialization
import Mathlib.RingTheory.Valuation.Integral

/-! Записка 47. Подъём корня над кольцом нормирования поля,
алгебраически замкнутого в характеристике нуль или в иной
характеристике. Простота корня здесь ещё не требуется. -/
namespace Septic
open Polynomial IsLocalRing
variable {M : Type} [Field M] [IsAlgClosed M] {V : ValuationSubring M}

theorem lift_residue_root {p : Polynomial V} (hp : p.Monic) {a : Resid V}
    (ha : (p.map (residue V)).eval a = 0) : ∃ z : V, p.eval z = 0 ∧ residue V z = a := by
  induction hn' : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hn : p.natDegree ≠ 0 := by
      intro he
      have hh := hp.coeff_natDegree
      rw [he] at hh
      rw [eq_C_of_natDegree_eq_zero he,hh] at ha
      simp at ha
    have hd : (p.map V.subtype).degree ≠ 0 := by
      rw [degree_eq_natDegree (hp.map V.subtype).ne_zero,
        hp.natDegree_map V.subtype]
      exact_mod_cast hn
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (p.map V.subtype) hd
    have hx' : IsIntegral V x := ⟨p,hp,(eval_map V.subtype x).symm.trans hx⟩
    obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx'
    have hr : p.IsRoot u := by
      apply (show Function.Injective V.subtype from Subtype.val_injective)
      change V.subtype (p.eval u) = _
      rw [map_zero,← eval₂_at_apply,← eval_map,show V.subtype u = x from hu]
      exact hx
    by_cases h : residue V u = a
    · exact ⟨u,hr,h⟩
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr hr
    have hq := (monic_X_sub_C u).of_mul_monic_left hp
    have he : q.natDegree < n := by
      rw [(monic_X_sub_C u).natDegree_mul hq,natDegree_X_sub_C] at hn'
      omega
    rw [Polynomial.map_mul,eval_mul] at ha
    have hu' : eval a (Polynomial.map (residue V) (X-C u)) ≠ 0 := by
      simpa using sub_ne_zero.mpr (Ne.symm h)
    obtain ⟨z,hz,hz'⟩ := ih _ he hq ((mul_eq_zero.mp ha).resolve_left hu') rfl
    exact ⟨z,by rw [eval_mul,hz,mul_zero],hz'⟩

end Septic
