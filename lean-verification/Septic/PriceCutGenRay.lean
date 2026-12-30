import Septic.CostOrbit

/-! Записка 58. §3. Проективные точки, стабилизаторы и отношения координат. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
abbrev Vec (n : ℕ) (M : Type) := Fin n → M
abbrev Rep (n : ℕ) (M G : Type) [Field M] [Group G] := G →* Module.End M (Vec n M)
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}

def Ray (x y : Vec n M) : Prop := ∃ c : M, c ≠ 0 ∧ c • x = y

theorem Ray.refl (x : Vec n M) : Ray x x := ⟨1,one_ne_zero,one_smul _ _⟩

theorem Ray.symm (h : Ray x y) : Ray y x := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,inv_smul_smul₀ hc _⟩

theorem Ray.trans (h : Ray x y) (t : Ray y z) : Ray x z := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := t
  exact ⟨d*c,mul_ne_zero hd hc,mul_smul _ _ _⟩

theorem Ray.linear (h : Ray x y) (f : Module.End M (Vec n M)) : Ray (f x) (f y) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c,hc,(map_smul f c x).symm⟩

theorem Ray.ne_zero (h : Ray x y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  exact smul_ne_zero hc hx

theorem Ray.ratio (h : Ray x y) (i j : Fin n) : x i / x j = y i / y j := by
  obtain ⟨c,hc,rfl⟩ := h
  exact (mul_div_mul_left _ _ hc).symm

theorem Ray.cross (h : Ray x y) (i j : Fin n) : x i * y j = x j * y i := by
  obtain ⟨c,_,rfl⟩ := h
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem of_cross (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ i j, x i * y j = x j * y i) : Ray x y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  have he : (y j / x j) • x = y := by
    funext i
    change y j / x j * x i = y i
    rw [div_mul_eq_mul_div,div_eq_iff hj,mul_comm (y j),h,mul_comm]
  exact ⟨_,fun hc => hy (by rw [← he,hc,zero_smul]),he⟩

theorem of_ratios (hx : x ≠ 0) (_hy : y ≠ 0)
    (h : ∀ i j, x i / x j = y i / y j) : Ray x y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  have hj' : y j ≠ 0 := by
    intro he
    have := h j j
    rw [div_self hj,he,div_zero] at this
    exact one_ne_zero this
  refine ⟨_,div_ne_zero hj' hj,?_⟩
  funext i
  change y j / x j * x i = y i
  rw [div_mul_eq_mul_div,div_eq_iff hj,mul_comm (y j)]
  exact (div_eq_div_iff hj hj').mp (h i j)

theorem acted_ne (R : Rep n M G) (g : G) (hx : x ≠ 0) : R g x ≠ 0 := by
  intro h
  have hh := congrArg (R g⁻¹) h
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at hh
  exact hx hh

def Free (R : Rep n M G) (x : Vec n M) : Prop :=
  ∀ g : G, Ray (R g x) x → g = 1

theorem Ray.free (h : Ray x y) (hx : Free R x) : Free R y :=
  fun g hg => hx g (((h.linear (R g)).trans hg).trans h.symm)

theorem Free.separate (h : Free R x) {g t : G} (he : Ray (R g x) (R t x)) : g = t := by
  have hh := he.linear (R t⁻¹)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel,
    map_one,Module.End.one_apply] at hh
  exact (inv_mul_eq_one.mp (h _ hh)).symm

end CutGen

end Septic.Price
