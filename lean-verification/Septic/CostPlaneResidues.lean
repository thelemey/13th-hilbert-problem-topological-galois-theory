import Septic.CostPlaneExists

/-! Записка 60. §4. Координаты специального слоя в образе алгебраически замкнутого основного поля. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

theorem special_exists [CharZero M] [IsAlgClosed M] (e : Fin m ⊕ Fin r ≃ Fin n) :
    ∃ b : Fin m → M, Special r b := by
  obtain ⟨t,ht,hm⟩ := plane_zero (specialPlane M e)
  have hn := plane_affine ht hm
  have hh : PlaneSol (specialPlane M e) (fun j => (t 0)⁻¹*t j) :=
    ⟨inv_mul_cancel₀ hn,plane_moments hm _⟩
  exact ⟨_,hh.special⟩

theorem special_constants {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [CharZero M]
    (j : k →+* M) (h : PlaneSol (specialPlane M e) t) (hr : 0 < r) :
    ∃ b : Fin m → k, Function.Injective b ∧ ∀ i : Fin m, t i.succ = j (b i) := by
  obtain ⟨y,hy⟩ := special_exists (M:=k) e
  have he : Special r (j ∘ y) := by
    intro l
    simpa only [map_sum,map_pow,map_neg,map_natCast,Function.comp_apply] using congrArg j (hy l)
  obtain ⟨p,hp⟩ := h.special.permute he (h.special.injective hr)
  exact ⟨y ∘ p,(hy.injective hr).comp p.injective,fun i => (hp i).symm⟩

theorem distinct_permutations {k : Type} [Field k] {j : k →+* Resid V} {b : Fin m → k}
    (hi : Function.Injective b) (f : Equiv.Perm (Fin m) → PlanePoints A)
    (hf : ∀ (p : Equiv.Perm (Fin m)) (i : Fin m), Reduces V ((f p).val (p i).succ) (j (b i))) :
    Function.Injective f := by
  intro p q he
  apply Equiv.ext
  intro i
  have hh := hf p i
  rw [he] at hh
  have hg := hf q (q.symm (p i))
  rw [Equiv.apply_symm_apply] at hg
  have ha := hi (j.injective (hh.unique hg))
  exact (q.symm_apply_eq.mp ha.symm)

end Septic.Cost
