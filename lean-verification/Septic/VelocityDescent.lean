import Septic.SepticVelocity

/-! Записка 41, §10. Коэффициенты квадратичного векторного поля
однозначны, поэтому при дифференцировании с базы они лежат на базе. -/
namespace Septic
open Polynomial IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k M] [Algebra E M]
    {y : Label → M}

theorem unique_quadratic (hi : Function.Injective y) {u v w a b c : M}
    (h : ∀ i, u+v*y i+w*y i^2 = a+b*y i+c*y i^2) :
    u = a ∧ v = b ∧ w = c := by
  let p := C (u-a) + C (v-b)*X + C (w-c)*X^2
  have hp : p = 0 := by
    apply vanishes_at_seven hi
    · unfold p
      compute_degree!
    intro i
    simp [p]
    linear_combination h i
  have hc (i : ℕ) : p.coeff i = 0 := by rw [hp,coeff_zero]
  have hg := And.intro (hc 0) (And.intro (hc 1) (hc 2))
  simp only [p,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] at hg
  simpa [sub_eq_zero] using hg

variable [Algebra k E] [IsGalois E M] [FiniteDimensional E M]
    {δ : Derivation k E E} {d : Derivation k M M} (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hy : PermutesSeven ρ y)

include hy in
theorem velocity_descent (hi : Function.Injective y) (hd : ExtendsDerivation δ d)
    (hv : QuadraticVelocity d y) :
    ∃ a b c : E, ∀ i, d (y i) = algebraMap E M a + algebraMap E M b*y i +
      algebraMap E M c*y i^2 := by
  obtain ⟨u,v,w,h⟩ := hv
  have hf (σ : M ≃ₐ[E] M) : σ u = u ∧ σ v = v ∧ σ w = w := by
    obtain ⟨g,rfl⟩ := ρ.surjective σ
    apply unique_quadratic hi
    intro i
    have he := congrArg (ρ g) (h (g⁻¹ • i))
    rw [hd.commutes,map_add,map_add,map_mul,map_mul,map_pow,hy g,smul_inv_smul,h] at he
    exact he.symm
  have hb (z : M) (hz : ∀ σ : M ≃ₐ[E] M, σ z = z) : z ∈ (⊥ : IntermediateField E M) :=
    by rw [IsGalois.mem_bot_iff_fixed]; exact hz
  obtain ⟨a,rfl⟩ := mem_bot.mp (hb u (fun σ => (hf σ).1))
  obtain ⟨b,rfl⟩ := mem_bot.mp (hb v (fun σ => (hf σ).2.1))
  obtain ⟨c,rfl⟩ := mem_bot.mp (hb w (fun σ => (hf σ).2.2))
  exact ⟨a,b,c,h⟩

omit [FiniteDimensional E M] in
include hy in
theorem velocity_of_one (hd : ExtendsDerivation δ d) {a b c : E} (j : Label)
    (hj : d (y j) = algebraMap E M a + algebraMap E M b*y j + algebraMap E M c*y j^2) :
    QuadraticVelocity d y := by
  refine ⟨algebraMap E M a,algebraMap E M b,algebraMap E M c,?_⟩
  intro i
  obtain ⟨g,hg⟩ := moveLabel j i
  have he := congrArg (ρ g) hj
  rw [hd.commutes,map_add,map_add,map_mul,map_mul,map_pow,hy g,hg,
    AlgEquiv.commutes,AlgEquiv.commutes,AlgEquiv.commutes] at he
  exact he

end Septic
