import Septic.CostPlaneRegular

/-! Записка 60. §4. Специализация в любой регулярный слой инъективна на всех геометрических точках над нормированным полем. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

variable {B : Fin n × Fin (m+1) → Resid V}

theorem regular_reduce (hA : ∀ p, Reduces V (A p) (B p)) (hr : RegularPlane B)
    (h : PlaneSol A t) : ∃ w, PlaneSol B w ∧ ∀ j, Reduces V (t j) (w j) := by
  obtain ⟨c,w,_,hw,i,hi⟩ :=
    integral_coordinates V t ⟨0,h.1.symm ▸ (show (1:M) ≠ 0 from one_ne_zero)⟩
  have hm := plane_reduced_moments (plane_moments h.2 c) hA hw
  have hn := hr.1 w (fun he => hi (congrFun he _)) hm
  have h₀ := hw 0
  rw [h.1,mul_one] at h₀
  refine ⟨fun j => (w 0)⁻¹ * w j,⟨inv_mul_cancel₀ hn,plane_moments hm _⟩,fun j => ?_⟩
  have he := (h₀.inv hn).mul (hw j)
  rwa [inv_mul_cancel_left₀ (h₀.ne_zero hn)] at he

variable [CharZero (Resid V)]

theorem regular_lift_unique (hA : ∀ p, Reduces V (A p) (B p))
    (hr : RegularPlane B) (hs : PlaneSol A s) (ht : PlaneSol A t)
    (hw : PlaneSol B w)
    (h₁ : ∀ j, Reduces V (s j) (w j)) (h₂ : ∀ j, Reduces V (t j) (w j)) :
    s = t := by
  by_contra hn
  have hd : ∃ j, s j - t j ≠ 0 := by simpa [sub_eq_zero,funext_iff] using hn
  obtain ⟨c,b,_,hb,i,hi⟩ := integral_coordinates V (fun j => s j - t j) hd
  have h₀ := hb 0
  rw [hs.1,ht.1,sub_self,mul_zero] at h₀
  have hb' (j) : Reduces V (c*(plane A s j-plane A t j)) (plane B b j) := by
    simpa only [plane_scale,plane_sub] using plane_reduce hA hb j
  have hc : b = 0 := hr.2 _ hw _ ⟨h₀.unique (Reduces.zero V),
    moments_linear hs.2 ht.2 (plane_reduce hA h₁) (plane_reduce hA h₂) hb'⟩
  exact hi (congrFun hc i)

theorem regular_specialization (hA : ∀ p, Reduces V (A p) (B p)) (hr : RegularPlane B) :
    Nonempty (PlanePoints A ↪ PlanePoints B) := by
  choose w hw h₁ using fun t : PlanePoints A => regular_reduce hA hr t.property
  refine ⟨⟨fun t => ⟨_,hw t⟩,fun s t he => Subtype.ext ?_⟩⟩
  apply regular_lift_unique hA hr s.property t.property (hw s) (h₁ s)
  rw [show w s = w t from congrArg Subtype.val he]
  exact h₁ t

end Septic.Cost
