import Septic.WildSaturation

/-! Записка 56. §4. Полулинейная совместимость на всём расширении по степенному базису. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt IsLocalRing
open scoped Classical IntermediateField
variable {M N : Type} [Field M] [Field N] [Algebra M N]
    {V : ValuationSubring M} {W : ValuationSubring N}
    {b : M} {y : N} {u : Resid V} {z : Resid W}
variable [Algebra (Resid V) (Resid W)] (hv : ExtendsPlace V W (algebraMap (Resid V) (Resid W)))
    (hy : y^17-y = algebraMap M N b) (hg : M⟮y⟯ = ⊤)
    (hz : z^17-z = algebraMap (Resid V) (Resid W) u)
    (hi : Irreducible (stepPoly u))
variable {C k : Type} [Field C] [Field k] [Algebra C M] [Algebra C N]
    [Algebra k (Resid V)] [Algebra k (Resid W)]
    (σ : A7 →* (M ≃ₐ[C] M)) (τ : A7 →* (Resid V ≃ₐ[k] Resid V))
    (hr : ∀ g a t, Reduces V a t → Reduces V (σ g a) (τ g t))
    (β : A7 →* (N ≃ₐ[C] N)) (γ : A7 →* (Resid W ≃ₐ[k] Resid W))
    (he : ∀ g a, β g (algebraMap M N a) = algebraMap M N (σ g a))
    (hf : ∀ g a, γ g (algebraMap (Resid V) (Resid W) a) =
      algebraMap (Resid V) (Resid W) (τ g a))

include hr hv he hf

theorem compatible_coefficient (g : A7) {a : M} {t : Resid V}
    (ha : Reduces W (algebraMap M N a) (algebraMap (Resid V) (Resid W) t)) :
    Reduces W (β g (algebraMap M N a)) (γ g (algebraMap (Resid V) (Resid W) t)) := by
  rw [he,hf]
  exact hv.map (hr g a t (hv.descend ha))

include hy hg hz hi

theorem compatible_step (hs : Reduces W y z) (hβ : ∀ g, β g y = y) (hγ : ∀ g, γ g z = z)
    (g : A7) (x : N) (t : Resid W) (hx : Reduces W x t) : Reduces W (β g x) (γ g t) := by
  letI := step_finite hy hg
  have hb : BaseResidue M (Resid V) W := hv.base
  have hu (i : Fin 17) : Reduces W (y^i.val) (z^i.val) := hs.pow _
  have hn : finrank M N ≤ Fintype.card (Fin 17) := by
    rw [Fintype.card_fin];exact step_bound hy hg
  obtain ⟨f,r,hx',ht',ha⟩ := hb.expansion hu (residual_independent hz hi) hn hx
  rw [← hx',← ht',map_sum,map_sum]
  apply Reduces.sum
  intro i
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,map_pow,map_pow,hβ,hγ]
  exact (compatible_coefficient hv σ τ hr β γ he hf g (ha i)).mul (hs.pow _)

end Septic.Wild
