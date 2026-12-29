import Septic.HasseSkew

/-! Записка 55. §3. Явный базис из пятнадцати треугольников с общей вершиной 0. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

abbrev Pair := {p : Fin 6 × Fin 6 // p.1 < p.2}

theorem pairs_card : Fintype.card Pair = 15 := by decide +kernel

def edge (k : Type) [Field k] (i : Fin 6) (a : Label) : k :=
  (if a = i.succ then 1 else 0) - (if a = 0 then 1 else 0)

def star (k : Type) [Field k] (p : Pair) : Skew k :=
  ⟨fun i j => edge k p.val.1 i * edge k p.val.2 j - edge k p.val.2 i * edge k p.val.1 j,
    by
      constructor
      · intro i j
        rw [neg_sub,mul_comm (edge k p.val.1 j),mul_comm (edge k p.val.2 j)]
      intro i
      have he (a : Fin 6) : ∑ j, edge k a j = 0 := by simp [edge,sum_sub_distrib]
      simp only [sum_sub_distrib,← mul_sum,he,mul_zero,sub_zero]⟩

def restrictPair (k : Type) [Field k] : Skew k →ₗ[k] (Pair → k) :=
  LinearMap.pi fun p => (LinearMap.proj p.val.2.succ).comp
    ((LinearMap.proj p.val.1.succ).comp (skew k).subtype)

theorem restrict_star (k : Type) [Field k] (p : Pair) :
    restrictPair k (star k p) = Pi.single p 1 := by
  funext q
  change edge k p.val.1 q.val.1.succ * edge k p.val.2 q.val.2.succ -
    edge k p.val.2 q.val.1.succ * edge k p.val.1 q.val.2.succ = _
  have hp := p.property
  have hq := q.property
  by_cases h : q = p
  · subst q
    simp [edge,hp.ne,hp.ne']
  have h1 : q.val.1 = p.val.1 → q.val.2 ≠ p.val.2 :=
    fun h1 h2 => h (Subtype.ext (Prod.ext h1 h2))
  have h2 : q.val.1 = p.val.2 → q.val.2 ≠ p.val.1 := by omega
  by_cases ha : q.val.1 = p.val.1
  · simp [edge,ha,h1 ha,hp.ne,h]
  by_cases hb : q.val.1 = p.val.2
  · simp [edge,hb,h2 hb,hp.ne',h]
  simp [edge,ha,hb,h]

theorem restrict_surjective (k : Type) [Field k] : Function.Surjective (restrictPair k) := by
  intro x
  refine ⟨∑ p, x p • star k p,?_⟩
  rw [map_sum]
  funext q
  simp [restrict_star,sum_apply,Pi.single_apply]

theorem restrict_injective [CharP k 17] : Function.Injective (restrictPair k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro W he
  have hb := balanced W
  have h (i j : Fin 6) (hij : i < j) : W.val i.succ j.succ = 0 :=
    congrFun he ⟨(i,j),hij⟩
  have hs (i j : Fin 6) : W.val i.succ j.succ = 0 := by
    rcases lt_trichotomy i j with ht|rfl|ht
    · exact h i j ht
    · exact hb.diagonal (k:=k) _
    · rw [hb.skew,h _ _ ht,neg_zero]
  have h0 (i : Fin 6) : W.val i.succ 0 = 0 := by
    have hr := hb.rows i.succ
    simpa only [Fin.sum_univ_succ,hs,sum_const_zero,add_zero] using hr
  apply Subtype.ext
  funext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases (hb.diagonal (k:=k) _) (fun b => ?_) j
    rw [hb.skew,h0,neg_zero]
    rfl
  · exact Fin.cases (h0 a) (fun b => hs a b) j

noncomputable def triangles (k : Type) [Field k] [CharP k 17] :
    Skew k ≃ₗ[k] (Pair → k) :=
  LinearEquiv.ofBijective (restrictPair k) ⟨restrict_injective,restrict_surjective k⟩

theorem dimension (k : Type) [Field k] [CharP k 17] : finrank k (Skew k) = 15 := by
  rw [(triangles k).finrank_eq,finrank_pi,pairs_card]


end Wedges

end Septic.HasseWitt
