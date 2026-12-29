import Septic.FrobeniusModelAction

/-! Записка 54. §§4–5. Оба геометрических рода, знак смены порядка и нулевой оператор Картье на кривой пар. -/
namespace Septic.Frobenius
open Finset KaehlerDifferential Ninety Module
open scoped KaehlerDifferential Classical
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R] [IsAlgClosed k]
    {τ : A7 →* (R ≃ₐ[k] R)} {x : Label → R} {i j : Label} {s : R}
    (hi : Function.Injective x) (he : ∀ g i, τ g (x i) = x (g • i)) (hij : i ≠ j)
    (hp : sevenPolynomial x = poly 14 s)

def PairResult (k : Type) [Field k] [IsAlgClosed k] [Algebra k R] (y z : R) : Prop :=
  let A := ordered k y z
  let B := unordered k y z
  CurveField k B ∧ finrank k (holomorphicSpace k B) = 0 ∧
  ∃ (h : CurveField k A) (μ : A ≃ₐ[k] A),
    (∀ a : A, a.val = y → (μ a).val = z) ∧ (∀ a : A, a.val = z → (μ a).val = y) ∧
    finrank k (holomorphicSpace k A) = 1 ∧
    ∀ ω : Ω[A⁄k], Holomorphic ω → Monodromy.action μ ω = -ω ∧ Cartier h ω = 0

include hi he hij hp
theorem pair_genus : PairResult k (x i) (x j) := by
  let t := coord (x i+x j) (x i*x j)
  let w := ordinate (x i) (x j)
  have ht := moving_coord hi he hij hp
  obtain ⟨_,_,hw,hc,_,hb,ha⟩ := pair_model hi he hij hp
  obtain ⟨g,hg,hg'⟩ := SevenRelations.two i j j i hij (Ne.symm hij)
  let σ := τ g
  have h₁ : σ (x i) = x j := by rw [show σ = τ g from rfl,he,hg]
  have h₂ : σ (x j) = x i := by rw [show σ = τ g from rfl,he,hg']
  have hu : σ t = t := by
    unfold t coord topCubic bottomCubic
    simp only [map_div₀,map_add,map_mul,map_sub,map_pow,map_ofNat,h₁,h₂,add_comm (x j) (x i),
      mul_comm (x j) (x i)]
  have hv : σ w = -w := by
    change σ ((x i-x j)*denom t/t) = -((x i-x j)*denom t/t)
    rw [map_div₀,map_mul,map_sub,h₁,h₂,hu,← neg_sub (x i) (x j)]
    simp only [denom,map_sub,map_mul,map_add,map_pow,map_ofNat,hu,neg_mul,neg_div]
  obtain ⟨μ,hμ⟩ := stable_adjoin (s:={x i,x j}) σ (by
    rw [Set.image_insert_eq,Set.image_singleton,h₁,h₂,Set.pair_comm])
  obtain ⟨hf,hr,hk,hm⟩ := on_pair_field (σ:=σ) ha.symm ht hw hc μ hμ hu hv
  have hb' := simple_genus ht
  rw [← hb] at hb'
  refine ⟨hb'.1,hb'.2.2,hf,μ,fun a he => ?_,fun a he => ?_,hr,fun ω hω => ⟨hm ω hω,?_⟩⟩
  · rw [hμ,he,h₁]
  · rw [hμ,he,h₂]
  exact ((kernel_iff hf).mp (by rw [hk];exact hω)).2

end Septic.Frobenius
