import Septic.Triples
import Mathlib.LinearAlgebra.BilinearMap

/-! Записка 36, §8. Регулярный бимодуль в координатах (4).
Для конечных I и G произведения совпадают с прямыми суммами.
Вместо выбора базисов в Lᵢ используется Hom(V,Lᵢ). -/

noncomputable section
namespace Septic.Tube
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
    (ρ : A7 →* Module.End k V) (L : I → Type)
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

/-- Условие эквивариантности относительно левых сдвигов. -/
def inter : Submodule k (V →ₗ[k] ∀ i, A7 → L i) where
  carrier := {F | ∀ a v i g, F (ρ a v) i g = F v i (a⁻¹*g)}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {x y} hx hy a v i g => by
    change x (ρ a v) i g + y (ρ a v) i g = x v i (a⁻¹*g) + y v i (a⁻¹*g)
    rw [hx,hy]
  smul_mem' := fun t x hx a v i g => by
    change t • x (ρ a v) i g = t • x v i (a⁻¹*g)
    rw [hx]

/-- Любой набор линейных отображений продолжается с единицы на группу. -/
def extend (b : ∀ i, V →ₗ[k] L i) : inter ρ L :=
  ⟨{ toFun := fun v i g => b i (ρ g⁻¹ v)
     map_add' := fun x y => funext fun i => funext fun g => by simp
     map_smul' := fun t x => funext fun i => funext fun g => by simp },
   fun a v i g => by
     change b i (ρ g⁻¹ (ρ a v)) = b i (ρ (a⁻¹ * g)⁻¹ v)
     rw [mul_inv_rev,inv_inv,map_mul]; rfl⟩

/-- Формула (5) до ограничения правых сдвигов на Π'. -/
def regular : inter ρ L ≃ₗ[k] (∀ i, V →ₗ[k] L i) where
  toFun F i :=
    { toFun := fun v => F.val v i 1
      map_add' := fun x y => by simp
      map_smul' := fun t x => by simp }
  invFun := extend ρ L
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    funext i g
    change F.val (ρ g⁻¹ v) i 1 = F.val v i g
    rw [F.property,inv_inv,mul_one]
  right_inv b := by
    funext i
    apply LinearMap.ext
    intro v
    change b i (ρ (1 : A7)⁻¹ v) = b i v
    rw [inv_one,map_one]; rfl
  map_add' := fun x y => by funext i; apply LinearMap.ext; intro v; rfl
  map_smul' := fun t x => by funext i; apply LinearMap.ext; intro v; rfl

theorem regular_apply (F : inter ρ L) (i : I) (v : V) :
    regular ρ L F i v = F.val v i 1 := rfl

theorem recover (F : inter ρ L) (v : V) (i : I) (g : A7) :
    F.val v i g = regular ρ L F i (ρ g⁻¹ v) := by
  rw [regular_apply,F.property,inv_inv,mul_one]

/-- В (4) базисный вектор с меткой g переходит в g·(fᵢ p)⁻¹.
В координатах вектора это сдвиг аргумента вправо на fᵢ p. -/
theorem right_action (F F' : inter ρ L) (a : I → A7) :
    (∀ v i g, F'.val v i g = F.val v i (g * a i)) ↔
    ∀ i v, regular ρ L F' i v = regular ρ L F i (ρ (a i)⁻¹ v) := by
  constructor
  · intro h i v
    rw [regular_apply,h,one_mul,recover]
  intro h v i g
  rw [recover,h,recover ρ L F,mul_inv_rev,map_mul]; rfl

/-- Автоморфизмы из леммы 4 действуют в каждом слагаемом отдельно. -/
theorem twisted {P : Type} [Group P] {f : I → P →* A7} {q : P →* A7}
    (σ : I → MulAut A7) (hs : ∀ i p, f i p = σ i (q p))
    (p : P) (F F' : inter ρ L)
    (h : ∀ v i g, F'.val v i g = F.val v i (g * f i p)) (i : I) (v : V) :
    regular ρ L F' i v = regular ρ L F i (ρ (σ i (q p))⁻¹ v) := by
  rw [← hs]
  exact (right_action ρ L F F' (fun j => f j p)).mp h i v

end Septic.Tube
end
