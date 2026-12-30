import Septic.PriceUltraCut
import Septic.TorusUltraTransform

/-! Записка 58. §4. Специализация одной свободной точки и одновременной оценки числа решений. -/
namespace Septic.Price
open Cost Torus Torus.Ultra Filter
open scoped Classical
variable {I J M : Type} [Field M] {U : Ultrafilter I}
    {m n r : ℕ} {x : I → Fin n → M} {t : I → Fin (m+1) → M}

def GoodCut (x : Fin n → M) (m : ℕ) :=
  Function.Injective x ∧ Nonempty (Solutions x m ↪ Equiv.Perm (Fin m)) ∧
  ∃ t : Fin (m+1) → M, Sol x t ∧ Function.Injective (cut t ∘ x) ∧
    (∀ i, cut t (x i) ≠ 0) ∧ invSum (cut t ∘ x) ≠ 0

theorem eventual_good (h : GoodCut (family U x) m) :
    ∀ᶠ i in (U : Filter I), GoodCut (x i) m := by
  obtain ⟨hi,hb,s,hs,hj,hn,hu⟩ := h
  have he := eventual_bound (U:=U) (fun i t => Sol (x i) t) (fun t => Sol (family U x) t)
    (fun _ => family_sol.mpr) hb
  choose v hv using fun j => representative U (s j)
  let t (i : I) (j : Fin (m+1)) := v j i
  have ht : family U t = s := funext hv
  let y (i : I) := cut (t i) ∘ x i
  have hy : family U y = cut s ∘ family U x := by unfold y;rw [family_cut,ht]
  have h₀ : ∀ᶠ i in (U : Filter I), Sol (x i) (t i) :=
    family_sol.mp (by rw [ht];exact hs)
  have h₁ := family_injective (U:=U) (x:=y) (by rw [hy];exact hj)
  have h₂ : ∀ᶠ i in (U : Filter I), ∀ j, y i j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    apply germ_ne U (fun i => y i j)
    change family U y j ≠ 0
    rw [hy]
    exact hn j
  have h₃ : ∀ᶠ i in (U : Filter I), invSum (y i) ≠ 0 :=
    germ_ne U _ (by rw [family_sum,hy];exact hu)
  filter_upwards [family_injective hi,he,h₀,h₁,h₂,h₃] with i hi' he' h₀' h₁' h₂' h₃'
  exact ⟨hi',he',t i,h₀',h₁',h₂',h₃'⟩

theorem good_independent [IsAlgClosed M] {k : Type} [Field k] [CharZero k] [Algebra k M]
    {y : Fin n → M} (hy : AlgebraicIndependent k y)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hm : 0 < m) (hr : 2 ≤ r) : GoodCut y m := by
  obtain ⟨⟨t⟩,hf⟩ := count_solutions hy e (by omega)
  exact ⟨hy.injective,hf,t.val,t.property,t.property.distinct hy e hm (by omega),
    t.property.free hy e hr⟩

end Septic.Price
