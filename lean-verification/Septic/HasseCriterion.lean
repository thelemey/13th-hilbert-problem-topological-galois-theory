import Septic.HasseBound
import Septic.HasseVanishing
import Septic.HasseContraction

/-! Записка 55. §§3–5. Критерий обращения внешней формы в нуль на накрытии (2). -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius Ninety
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {a : k} {D : ℕ}
variable [IsAlgClosed k] [CharP k 17] [CharP M 17] {z : Label → M}
    (m : Cover k t z) {d : Derivation k M M} (hd : d t = t)
variable {four : Bool} {A : TestForm M four}

def LocalBound (d : Derivation k M M) (A : TestForm M four) :=
  ∀ (w : Place k M) (v : Positions four → Label → M), (∀ a i, w.val (v a i) ≤ 1) →
    w.val (A v) ≤ w.val (d (localParameter w.val))

def Killed (d : Derivation k M M) (A : TestForm M four) :=
  ∀ v : Positions four → Label → M, A (fun a i => v a i ^ 17) ∈ Set.range d

omit [CharP k 17] [CharP M 17] [IsAlgClosed k] in
theorem scaled_columns (A : TestForm M four) (I : Parts four) (t : M) (z : Label → M) :
    A (columns (fun i => z i/t) I) = A (columns z I) / t^partWeight I := by
  let c (a : Positions four) := (t ^ part I a)⁻¹
  have he : columns (fun i => z i/t) I = fun a => c a • columns z I a := by
    funext a i
    rw [columns,div_pow,div_eq_mul_inv,Pi.smul_apply,smul_eq_mul,columns,mul_comm]
  rw [he]
  refine (A.toMultilinearMap.map_smul_univ c (columns z I)).trans ?_
  rw [smul_eq_mul,div_eq_mul_inv]
  simp only [c,prod_inv_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← pick_weight]
  exact mul_comm _ _

include m hd

theorem Cover.contraction (hb : LocalBound d A) (I : Parts four)
    (hr : A (columns z I) ∈ k⟮t⟯) :
    ∃ P : k[X], aeval t P = A (columns z I) ∧ P.support ⊆ Ico 1 (partWeight I) := by
  apply m.supported hd hr
  · intro w hw
    apply hb
    intro a i
    rw [columns,map_pow]
    exact pow_le_one₀ zero_le' (finite_root (m.roots.roots i) hw)
  intro w hw
  obtain ⟨u,hu,_⟩ := (m.infinite hw).2.2
  rw [← scaled_columns]
  apply hb
  intro a i
  rw [columns,map_pow]
  exact pow_le_one₀ zero_le' (finite_value (hu i))

theorem Cover.test_zero (hc : IgnoresConstants A) (hb : LocalBound d A)
    (he : Killed d A) (hr : ∀ I, A (columns z I) ∈ k⟮t⟯) : A = 0 := by
  choose P hp hs using fun I => m.contraction hd hb I (hr I)
  have hz : P = 0 := by
    apply vanish_of_exact m.properties.1 m.separating hd P hs
    intro I
    rw [eval_transformed m.roots.roots hc P hp]
    exact he _
  apply form_ext m.roots.inj hc
  intro I
  rw [← hp,hz,Pi.zero_apply,map_zero]

end Septic.HasseWitt
