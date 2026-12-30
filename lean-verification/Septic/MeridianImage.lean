import Septic.ProjectorLattice
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Записка 37, §10. Вывод для образа монодромии при заданных данных
на вещественном пространстве и его голоморфной части. -/
namespace Septic.MeridianImage

variable {G : Type} [Group G] {s : Set G}

theorem generators_commute (hs : Subgroup.closure s = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) (x y : G) : Commute x y := by
  have hc := Subgroup.closure_le_centralizer_centralizer s
  rw [hs] at hc
  exact Set.centralizer_centralizer_comm_of_comm h x
    (hc (Subgroup.mem_top x)) y (hc (Subgroup.mem_top y))

theorem generators_exponent (hs : Subgroup.closure s = ⊤)
    (hc : ∀ x y : G, Commute x y) {n : ℕ} (h : ∀ x ∈ s, x ^ n = 1) (x : G) :
    x ^ n = 1 := by
  have hx : x ∈ Subgroup.closure s := by rw [hs]; exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact h y hy
  | one => exact one_pow _
  | mul a b _ _ ha hb => rw [(hc a b).mul_pow,ha,hb,one_mul]
  | inv y _ hy => rw [inv_pow,hy,inv_one]

variable {K A : Type} [CommRing K] [Ring A] [Algebra K A]

theorem eigen_power {P : A} (hp : P * P = P) (u : K) (n : ℕ) :
    (1 + (u-1) • P)^n = 1 + (u^n-1) • P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ,add_mul,one_mul,mul_add,mul_one,
      smul_mul_assoc,mul_smul_comm,hp,smul_smul]
    have he : u^n*u-1 = (u-1) + ((u^n-1)+(u^n-1)*(u-1)) := by ring
    rw [he,add_smul,add_smul,add_assoc]

variable {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module K W]
    {L : Submodule ℤ E} [DiscreteTopology L]
    {ρ : G →* Module.End K W}
    {P : G → Module.End ℝ E} {Q : G → Module.End K W} {u : G → K}

/-- В приложении j переводит вещественный класс в его часть типа (1,0).
Достаточно сюръективности j и совместимости с проекторами. -/
theorem abelian (hs : Subgroup.closure s = ⊤) (hr : Function.Injective ρ)
    (hL : Submodule.span ℝ (L : Set E) = ⊤)
    (hp : ∀ g ∈ s, LatticeProjection.Orthogonal (P g))
    (hl : ∀ g ∈ s, ∀ x ∈ L, P g x ∈ L)
    {j : E → W} (hj : Function.Surjective j)
    (hjP : ∀ g ∈ s, ∀ x, j (P g x) = Q g (j x))
    (hρ : ∀ g ∈ s, ρ g = 1 + (u g-1) • Q g) :
    ∀ x y : G, Commute x y := by
  apply generators_commute hs
  intro a ha b hb
  have hc := LatticeProjection.commute (hp a ha) (hp b hb) (hl a ha) (hl b hb) hL
  have he : Commute (Q a) (Q b) := by
    change Q a * Q b = Q b * Q a
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := hj w
    change Q a (Q b (j x)) = Q b (Q a (j x))
    rw [← hjP b hb,← hjP a ha,← hjP a ha,← hjP b hb]
    exact congrArg j (LinearMap.congr_fun hc.eq x)
  apply hr
  rw [map_mul,map_mul,hρ a ha,hρ b hb]
  exact (Commute.add_left (Commute.one_left _)
    (Commute.add_right (Commute.one_right _)
      ((he.smul_left (u a-1)).smul_right (u b-1)))).eq

theorem exponent (hs : Subgroup.closure s = ⊤) (hr : Function.Injective ρ)
    (hc : ∀ x y : G, Commute x y) {n : ℕ}
    (hu : ∀ g ∈ s, u g ^ n = 1)
    (hp : ∀ g ∈ s, Q g * Q g = Q g)
    (hρ : ∀ g ∈ s, ρ g = 1 + (u g-1) • Q g) :
    ∀ x : G, x ^ n = 1 := by
  apply generators_exponent hs hc
  intro g hg
  apply hr
  rw [map_pow,map_one,hρ g hg,eigen_power (hp g hg),hu g hg,sub_self,zero_smul,add_zero]

theorem cusps (hs : Subgroup.closure s = ⊤) (hr : Function.Injective ρ)
    (hL : Submodule.span ℝ (L : Set E) = ⊤)
    (hp : ∀ g ∈ s, LatticeProjection.Orthogonal (P g))
    (hl : ∀ g ∈ s, ∀ x ∈ L, P g x ∈ L)
    {j : E → W} (hj : Function.Surjective j)
    (hjP : ∀ g ∈ s, ∀ x, j (P g x) = Q g (j x))
    (hρ : ∀ g ∈ s, ρ g = 1 + (u g-1) • Q g)
    (hu : ∀ g ∈ s, u g ^ 6 = 1) :
    (∀ x y : G, Commute x y) ∧ (∀ x : G, x ^ 6 = 1) := by
  have hc := abelian hs hr hL hp hl hj hjP hρ
  refine ⟨hc,exponent hs hr hc hu ?_ hρ⟩
  intro g hg
  apply LinearMap.ext
  intro w
  obtain ⟨x,rfl⟩ := hj w
  change Q g (Q g (j x)) = Q g (j x)
  rw [← hjP g hg,← hjP g hg,(hp g hg).idem]

end Septic.MeridianImage
