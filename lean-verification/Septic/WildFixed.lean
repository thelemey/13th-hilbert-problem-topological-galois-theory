import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-! Записка 56. §2, лемма 2. Ненулевой неподвижный вектор в положительной характеристике. -/
namespace Septic.Wild
open Finset Module
open scoped Classical
variable {k E G : Type} [Field k] [AddCommGroup E] [Module k E] [Group G]

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Finite G]

theorem fixed_vector (hg : IsPGroup p G) (T : G → E →ₗ[k] E)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ g h x, T (g*h) x = T g (T h x))
    (W : Submodule k E) (hw : ∀ g, ∀ x ∈ W, T g x ∈ W) {x : E} (hx : x ∈ W) (hn : x ≠ 0) :
    ∃ y ∈ W, y ≠ 0 ∧ ∀ g, T g y = y := by
  let j := ZMod.castHom (dvd_refl p) k
  letI : Module (ZMod p) E := Module.compHom E j
  let V := Submodule.span (ZMod p) (Set.range (fun g => T g x))
  have hs : ∀ y ∈ V, y ∈ W := by
    intro y hy
    refine Submodule.span_induction ?_ W.zero_mem (fun _ _ _ _ h h' => W.add_mem h h') ?_ hy
    · rintro _ ⟨g,rfl⟩
      exact hw g x hx
    exact fun a _ _ h => W.smul_mem (j a) h
  have ht (g : G) : ∀ y ∈ V, T g y ∈ V := by
    intro y hy
    refine Submodule.span_induction ?_ (by rw [map_zero];exact V.zero_mem) ?_ ?_ hy
    · rintro _ ⟨h,rfl⟩
      exact Submodule.subset_span ⟨g*h,hm g h x⟩
    · intro u v _ _ hu hv
      rw [map_add]
      exact V.add_mem hu hv
    intro a u _ hu
    change T g (j a • u) ∈ V
    rw [map_smul]
    exact V.smul_mem a hu
  letI : MulAction G V := {
    smul g y := ⟨T g y.val,ht g _ y.property⟩
    one_smul y := Subtype.ext (h1 y.val)
    mul_smul g h y := Subtype.ext (hm g h y.val) }
  have hnv : x ∈ V := Submodule.subset_span ⟨1,h1 x⟩
  letI : Nontrivial V := ⟨⟨⟨x,hnv⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  letI : Module.Finite (ZMod p) V := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hc : Nat.card V = p ^ finrank (ZMod p) V := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  letI : Finite V := Nat.finite_of_card_ne_zero (by rw [hc];exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hv : p ∣ Nat.card V := by
    rw [hc]
    exact dvd_pow_self _ (finrank_pos.ne')
  obtain ⟨y,hy,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hv
    (a:=0) (MulAction.mem_fixedPoints.mpr (fun g => Subtype.ext (map_zero (T g))))
  exact ⟨y.val,hs y.val y.property,fun h => hne (Subtype.ext h.symm),
    fun g => congrArg Subtype.val (MulAction.mem_fixedPoints.mp hy g)⟩

end Septic.Wild
