import Septic.CostPlaneTangent

/-! Записка 60. §4. Инъективность редукции и верхняя оценка числа точек. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

variable [CharZero (Resid V)]

theorem plane_lift_unique (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p))
    (hr : 0 < r) (hs : PlaneSol A s) (ht : PlaneSol A t)
    (hw : PlaneSol (specialPlane (Resid V) e) w)
    (h₁ : ∀ j, Reduces V (s j) (w j)) (h₂ : ∀ j, Reduces V (t j) (w j)) :
    s = t := by
  by_contra hn
  have hd : ∃ j, s j - t j ≠ 0 := by simpa [sub_eq_zero,funext_iff] using hn
  obtain ⟨c,b,_,hb,i,hi⟩ := integral_coordinates V (fun j => s j - t j) hd
  have h₀ := hb 0
  rw [hs.1,ht.1,sub_self,mul_zero] at h₀
  have hb' (j) : Reduces V (c*(plane A s j-plane A t j)) (plane (specialPlane (Resid V) e) b j) := by
    simpa only [plane_scale,plane_sub] using plane_reduce hA hb j
  have hc : b = 0 := special_tangent hw hr ⟨h₀.unique (Reduces.zero V),
    moments_linear hs.2 ht.2 (plane_reduce hA h₁) (plane_reduce hA h₂) hb'⟩
  exact hi (congrFun hc i)

theorem plane_upper (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p))
    (hr : 0 < r) (s : PlanePoints A) :
    Nonempty (PlanePoints A ↪ Equiv.Perm (Fin m)) := by
  choose w hw h₁ using fun t : PlanePoints A => t.property.reduce hA
  choose f hf using fun t => (hw t).special.permute (hw s).special
    ((hw t).special.injective hr)
  refine ⟨⟨f,fun a b hab => Subtype.ext ?_⟩⟩
  have he : w a = w b := by
    funext j
    cases j using Fin.cases with
    | zero => rw [(hw a).1,(hw b).1]
    | succ i => exact (hf a i).symm.trans (by rw [hab]; exact hf b i)
  apply plane_lift_unique hA hr a.property b.property (hw a) (h₁ a)
  rw [he]
  exact h₁ b

end Septic.Cost
