import Septic.PriceSeriesBasis
import Septic.PriceSmallKernel
import Septic.RestrictGalois

/-! Записка 58. §5. Поле отношения сечений, ограниченное действие и его ядро. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
open MulAction Ninety Pic
open scoped Septic.Ninety
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}

theorem divides_by_section (hn : b ≠ 0) (hz : ∃ c d : k, z = c • a + d • b) :
    z/b ∈ k⟮a/b⟯ := by
  obtain ⟨c,d,rfl⟩ := hz
  rw [Algebra.smul_def,Algebra.smul_def,add_div,mul_div_assoc,mul_div_assoc,div_self hn,mul_one]
  exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

set_option maxHeartbeats 600000 in
theorem Preserved.ratio (hf : Preserved τ f)
    (ha : a ∈ divisorSpace k f) (hb : b ∈ divisorSpace k f) (hn : b ≠ 0)
    (hs : ∀ z ∈ divisorSpace k f, ∃ c d : k, z = c • a + d • b)
    (g : G) : ∀ z ∈ k⟮a/b⟯, τ g z ∈ k⟮a/b⟯ := by
  have hh : τ g (a/b) ∈ k⟮a/b⟯ := by
    rw [map_div₀,← div_div_div_cancel_right₀ hn (τ g a) (τ g b)]
    have h₀ := divides_by_section hn (hs _ (hf.stable g ha))
    have h₁ := divides_by_section hn (hs _ (hf.stable g hb))
    exact div_mem h₀ h₁
  have hx : k⟮a/b⟯ ≤ (k⟮a/b⟯).comap (τ g).toAlgHom := adjoin_simple_le_iff.mpr hh
  exact fun _ hz => hx hz

theorem ratio_kernel [Finite G] [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hd : Degree k f m) (hi : Function.Injective τ)
    (ha : a ∈ divisorSpace k f) (hb : b ∈ divisorSpace k f)
    (ht : Transcendental k (a/b)) (hs : ∀ g, ∀ z ∈ k⟮a/b⟯, τ g z ∈ k⟮a/b⟯) :
    Nat.card (restricted τ k⟮a/b⟯ hs).ker ≤ m := by
  let ψ := restricted τ k⟮a/b⟯ hs
  have he (g : ψ.ker) : (τ.comp ψ.ker.subtype) g (a/b) = a/b :=
    congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp g.property)
      (⟨a/b,mem_adjoin_simple_self k _⟩ : k⟮a/b⟯))
  letI := finite_parameter h.fg h.trdeg ht
  have hi' : Function.Injective (τ.comp ψ.ker.subtype) := hi.comp ψ.ker.subtype_injective
  exact (Nat.le_of_dvd finrank_pos (fixed_function_degree hi' he)).trans (pencil_degree h hd ha hb ht)

theorem scalar_fixes (hf : Preserved τ f) (ha : a ∈ divisorSpace k f)
    (hb : b ∈ divisorSpace k f) (hn : b ≠ 0)
    (hs : ∀ g, ∀ z ∈ k⟮a/b⟯, τ g z ∈ k⟮a/b⟯) (g : G) (c : k)
    (hc : seriesAction hf g = c • (1 : Module.End k (divisorSpace k f))) :
    restricted τ k⟮a/b⟯ hs g = 1 := by
  have he (z) (hz : z ∈ divisorSpace k f) : τ g z = c • z :=
    congrArg Subtype.val (DFunLike.congr_fun hc (⟨z,hz⟩ : divisorSpace k f))
  have hd : c ≠ 0 := by
    intro hh
    exact (map_ne_zero_iff (τ g) (τ g).injective).mpr hn (by rw [he _ hb,hh,zero_smul])
  have ht : τ g (a/b) = a/b := by
    rw [map_div₀,he _ ha,he _ hb,Algebra.smul_def,Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero_iff (algebraMap k D) (algebraMap k D).injective).mpr hd)]
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  change τ g x.val = x.val
  have hm := x.property
  generalize x.val = y at hm ⊢
  induction hm using adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.mp hz];exact ht
  | algebraMap z => exact (τ g).commutes z
  | add z t _ _ hz ht => rw [map_add,hz,ht]
  | mul z t _ _ hz ht => rw [map_mul,hz,ht]
  | inv z _ hz => rw [map_inv₀,hz]

end Septic.Price
