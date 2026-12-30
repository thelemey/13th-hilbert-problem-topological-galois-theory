import Mathlib.Order.Filter.FilterProduct
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 57. §5. Ультрастепень алгебраически замкнутого поля и покоординатное вычисление многочлена. -/
namespace Septic.Torus
open Filter Polynomial IntermediateField
open scoped Classical IntermediateField
variable {I M : Type} [Field M] (U : Ultrafilter I)

abbrev Ultra (U : Ultrafilter I) (M : Type) := Germ (U : Filter I) M

namespace Ultra

def germHom : (I → M) →+* Ultra U M := Germ.coeRingHom _

def atIndex (i : I) : (I → M) →+* M := Pi.evalRingHom (fun _ => M) i

theorem representative (x : Ultra U M) : ∃ f : I → M, germHom U f = x :=
  Germ.inductionOn x (fun f => ⟨f,rfl⟩)

theorem polynomial_lift (P : Polynomial (Ultra U M)) :
    ∃ Q : Polynomial (I → M), Q.map (germHom U) = P :=
  Polynomial.map_surjective (germHom (M:=M) U) (fun x => representative U x) P

theorem germ_zero (x : I → M) : germHom U x = 0 ↔ ∀ᶠ i in (U : Filter I), x i = 0 :=
  Germ.coe_eq

theorem germ_ne (x : I → M) (h : germHom U x ≠ 0) : ∀ᶠ i in (U : Filter I), x i ≠ 0 :=
  (U.em (fun i => x i = 0)).resolve_left (mt (germ_zero U x).mpr h)

theorem eval_zero (Q : Polynomial (I → M)) (x : I → M) :
    (Q.map (germHom U)).eval (germHom U x) = 0 ↔
      ∀ᶠ i in (U : Filter I), (Q.map (atIndex i)).eval (x i) = 0 := by
  rw [eval_map,eval₂_at_apply,germ_zero]
  have he (i : I) : (Q.map (atIndex i)).eval (x i) = Q.eval x i := by
    change (Q.map (atIndex i)).eval (atIndex i x) = atIndex i (Q.eval x)
    rw [eval_map,eval₂_at_apply]
  simp only [he]

theorem coeff_ne (Q : Polynomial (I → M)) (d : ℕ)
    (h : (Q.map (germHom U)).coeff d ≠ 0) :
    ∀ᶠ i in (U : Filter I), (Q.map (atIndex i)).coeff d ≠ 0 := by
  simp only [coeff_map] at h ⊢
  exact germ_ne U _ h

theorem root_if_coeff [IsAlgClosed M] (P : Polynomial M) {d : ℕ} (hd : 0 < d) :
    ∃ a : M, P.coeff d ≠ 0 → P.eval a = 0 := by
  by_cases h : P.coeff d = 0
  · exact ⟨0,fun h' => (h' h).elim⟩
  have ht : 0 < P.natDegree := hd.trans_le (le_natDegree_of_ne_zero h)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp ht).ne'
  exact ⟨a,fun _ => ha⟩

theorem closed [IsAlgClosed M] : IsAlgClosed (Ultra U M) := by
  apply IsAlgClosed.of_exists_root
  intro P hm hp
  obtain ⟨Q,rfl⟩ := polynomial_lift U P
  let d := (Q.map (germHom U)).natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have he := coeff_ne U Q d (leadingCoeff_ne_zero.mpr hp.ne_zero)
  choose x hx using fun i : I => root_if_coeff (Q.map (atIndex i)) hd
  exact ⟨germHom U x,(eval_zero U Q x).mpr (he.mono hx)⟩

end Ultra

end Septic.Torus
