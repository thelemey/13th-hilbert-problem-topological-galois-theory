import Septic.MonodromyComparison

/-! Записка 53. Подъём сравнения с общего слоя. Для проверки инъективности достаточно суммы двух образов. -/
namespace Septic.Monodromy
open Module
open scoped Classical
variable {k W Y Z V H : Type} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup V] [Module k V] [Group H] {A B : W →ₗ[k] Y}
    {T : H →* (V ≃ₗ[k] V)} {g : H}

theorem into_pair (q : Y →ₗ[k] Z) {x : Y}
    (hx : x ∈ LinearMap.range A ⊔ LinearMap.range B) :
    q x ∈ LinearMap.range (q.comp A) ⊔ LinearMap.range (q.comp B) := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨a,rfl⟩) (Submodule.mem_sup_right ⟨b,rfl⟩)

def Comparison.lift (q : Y →ₗ[k] Z)
    (hq : Set.InjOn q (↑(LinearMap.range A ⊔ LinearMap.range B) : Set Y))
    (c : Comparison T g (q.comp A) (q.comp B)) : Comparison T g A B where
  positive := c.positive
  negative := c.negative
  conj := c.conj
  compat := c.compat
  restrict := c.restrict.comp q
  inj := fun _ hx _ hy he => hq hx hy (c.inj (into_pair q hx) (into_pair q hy) he)
  hol := fun _ hx => c.hol _ (into_pair q hx)
  acts := c.acts

def fixes_image (T : H →* (V ≃ₗ[k] V)) (f : W →ₗ[k] V) : Subgroup H where
  carrier := {g | ∀ w, T g (f w) = f w}
  one_mem' := fun w => by rw [map_one];rfl
  mul_mem' := by
    intro g r hg hr w
    rw [map_mul,LinearEquiv.mul_apply,hr w,hg w]
  inv_mem' := by
    intro g hg w
    apply (T g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,hg w]
    rfl

theorem ker_fixes {Γ : Type} [Group Γ] (φ : Γ →* H) (f : W →ₗ[k] V) :
    φ.ker ≤ (fixes_image T f).comap φ := by
  intro g hg w
  change T (φ g) (f w) = f w
  rw [MonoidHom.mem_ker.mp hg,map_one]
  rfl

end Septic.Monodromy
