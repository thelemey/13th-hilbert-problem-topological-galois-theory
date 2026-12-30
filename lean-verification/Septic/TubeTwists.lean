import Septic.TubeFactor
import Septic.TubeRegular

/-! Записка 36, §8. Нетривиальный неприводимый источник, скрученные
двойственные слагаемые и точность действия на ненулевой части. -/

namespace Septic.Tube

variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
    {ρ : A7 →* Module.End k V} {L : I → Type}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

structure MovingIrreducible (ρ : A7 →* Module.End k V) : Prop where
  moved : ∃ (a : A7) (v : V), ρ a v ≠ v
  irreducible : ∀ W : Submodule k V, (∀ a v, v ∈ W → ρ a v ∈ W) → W = ⊥ ∨ W = ⊤

/-- В Hom(V,L) нет ненулевого инварианта, когда L тривиально. -/
theorem invariant_zero (hρ : MovingIrreducible ρ)
    {W : Type} [AddCommGroup W] [Module k W] (b : V →ₗ[k] W)
    (h : ∀ a v, b (ρ a v) = b v) : b = 0 := by
  have hs : ∀ a v, v ∈ LinearMap.ker b → ρ a v ∈ LinearMap.ker b :=
    fun a v hv => LinearMap.mem_ker.mpr ((h a v).trans (LinearMap.mem_ker.mp hv))
  rcases hρ.irreducible _ hs with hk|hk
  · obtain ⟨a,v,hm⟩ := hρ.moved
    exact (hm ((LinearMap.ker_eq_bot.mp hk) (h a v))).elim
  exact LinearMap.ker_eq_top.mp hk

/-- Даже на одной ненулевой координате неподвижность подгруппы
с полным образом невозможна. -/
theorem twists_fixed_zero {P : Type} [Group P] {q : P →* A7}
    (hq : Function.Surjective q) (hρ : MovingIrreducible ρ)
    (σ : I → MulAut A7) (b : ∀ i, V →ₗ[k] L i)
    (h : ∀ p i v, b i v = b i (ρ (σ i (q p))⁻¹ v)) : b = 0 := by
  funext i
  apply invariant_zero hρ (b i)
  intro a v
  obtain ⟨p,hp⟩ := hq ((σ i).symm a⁻¹)
  have he := h p i v
  rw [hp,MulEquiv.apply_symm_apply,inv_inv] at he
  exact he.symm

/-- Если нормальная подгруппа фиксирует один ненулевой вектор
скрученной суммы, её образ в A₇ тривиален. -/
theorem twists_kernel {P H : Type} [Group P] [Monoid H]
    (p : P →* H) {q : P →* A7} (hq : Function.Surjective q)
    (hρ : MovingIrreducible ρ) (σ : I → MulAut A7)
    {b : ∀ i, V →ₗ[k] L i} (hb : b ≠ 0)
    (h : ∀ x, p x = 1 → ∀ i v, b i v = b i (ρ (σ i (q x))⁻¹ v)) :
    p.ker ≤ q.ker := by
  refine (kernel_dichotomy p q hq).resolve_right fun hs => hb ?_
  exact twists_fixed_zero hs hρ σ b fun x => h x.val (MonoidHom.mem_ker.mp x.property)

/-- В частности, невозможна собственная прямая с любым
характером группы Π', даже если его спуск ещё не установлен. -/
theorem no_eigenline {P : Type} [Group P] {q : P →* A7}
    (hq : Function.Surjective q) (hρ : MovingIrreducible ρ) (σ : I → MulAut A7)
    (χ : P →* kˣ) (b : ∀ i, V →ₗ[k] L i)
    (h : ∀ x i v, (χ x : k) • b i v = b i (ρ (σ i (q x))⁻¹ v)) :
    b = 0 := by
  apply twists_fixed_zero (kill_solvable χ q hq) hρ σ b
  intro x i v
  have he := h x.val i v
  rw [MonoidHom.mem_ker.mp x.property,Units.val_one,one_smul] at he
  exact he

end Septic.Tube
