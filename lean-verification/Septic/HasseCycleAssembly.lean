import Septic.HasseCycleSplitting
import Septic.HasseCycleRotations

/-! Записка 55. §5. Сборка перестановки из циклов на корнях множителей. Считаются все неподвижные точки всех степеней. -/
namespace Septic.HasseWitt
open Polynomial Finset Equiv
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

namespace Cycles

def Realizes (p : k[X]) (ds : List ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (σ : Perm α) (x : α → k),
    Fintype.card α = ds.sum ∧ ds.length ≤ ds.sum ∧
    p = ∏ i, (X-C (x i)) ∧ (∀ i, x (σ i) = (x i)^17) ∧
    (∀ m, countFixed σ m = fixed ds m) ∧ (Perm.sign σ).val = parity ds

omit [CharP k 17] in
theorem realize_empty : Realizes (1:k[X]) [] := by
  refine ⟨Fin 0,inferInstance,inferInstance,1,fun _ => 0,?_⟩
  simp [countFixed,fixed,parity]

omit [CharP k 17] in
theorem Realizes.prepend {p q : k[X]} {ds : List ℕ} (h : Realizes p ds)
    {n : ℕ} (y : Fin (n+1) → k) (hq : q = ∏ i, (X-C (y i)))
    (hy : ∀ i, y (finRotate (n+1) i) = (y i)^17) : Realizes (q*p) ((n+1)::ds) := by
  obtain ⟨α,f,d,σ,x,hs,hl,hp,hx,hc,he⟩ := h
  refine ⟨Fin (n+1) ⊕ α,inferInstance,inferInstance,Equiv.sumCongr (finRotate (n+1)) σ,
    Sum.elim y x,?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin,hs,List.sum_cons]
  · rw [List.sum_cons,List.length_cons];omega
  · simp [Fintype.prod_sum_type,hp,hq]
  · rintro (i|i)
    · exact hy i
    exact hx i
  · intro m
    rw [count_sum,fixed_cons,hc]
  rw [Perm.sign_sumCongr,Units.val_mul,he,parity_cons n ds hl]

theorem realize_simple [IsAlgClosed k] (os : List Orbit) (h : ∀ o ∈ os, o.valid = true) :
    Realizes (ev (X:k[X]) (multiply os)) (os.map Orbit.size) := by
  induction os with
  | nil => rw [multiply,ev_one];exact realize_empty
  | cons o os ih =>
    obtain ⟨x,_,hx,hf⟩ := orbit_splitting (k:=k) (h o (List.mem_cons_self ..))
    rw [multiply,ev_times,List.map_cons]
    exact (ih fun a ha => h a (List.mem_cons_of_mem _ ha)).prepend x hx hf

end Cycles

end Septic.HasseWitt
