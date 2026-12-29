import Septic.MonodromyPullback

/-! Записка 53. Поле совпадения двух вложений. Отношение двух общих дифференциалов принадлежит этому полю. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}

def agreement (u v : M →ₐ[k] X) : IntermediateField k M where
  carrier := {z | u z = v z}
  add_mem' := fun {x y} (hx : u x = v x) (hy : u y = v y) =>
    show u (x+y) = v (x+y) by rw [map_add,map_add,hx,hy]
  mul_mem' := fun {x y} (hx : u x = v x) (hy : u y = v y) =>
    show u (x*y) = v (x*y) by rw [map_mul,map_mul,hx,hy]
  algebraMap_mem' := fun t => (u.commutes t).trans (v.commutes t).symm
  inv_mem' := fun x (hx : u x = v x) =>
    show u x⁻¹ = v x⁻¹ by rw [map_inv₀,map_inv₀,hx]

theorem pull_ratio (u : M →ₐ[k] X) (d : Derivation k M M)
    (s a : M) (hb : b ≠ 0) : pull d u s a = u (a/b) • pull d u s b := by
  rw [pull,pull,smul_smul,← map_mul,← mul_div_assoc,div_mul_cancel₀ _ hb]

theorem ratio_mem [CharZero X] (hs : Transcendental k s) (hd : d s ≠ 0)
    (hb : b ≠ 0) (ha : pull d u s a = pull d v s a)
    (he : pull d u s b = pull d v s b) : a/b ∈ agreement u v := by
  rw [pull_ratio u d s a hb,pull_ratio v d s a hb,he] at ha
  exact smul_left_injective X (pull_ne v hs hd hb) ha

theorem coefficient_mem [CharZero X] (hs : Transcendental k s) (hm : s ∈ agreement u v)
    (ha : pull d u s a = pull d v s a) : a/d s ∈ agreement u v := by
  change u s = v s at hm
  rw [pull,pull,hm] at ha
  have hn : D k X (v s) ≠ 0 := diff_ne (fun he =>
    hs ((isAlgebraic_algHom_iff v v.injective).mp he))
  exact smul_left_injective X hn ha

theorem ratio_trans [IsAlgClosed k] {ι : Type} {f : ι → M} (hi : LinearIndependent k f)
    {i j : ι} (hij : i ≠ j) : Transcendental k (f i / f j) := by
  intro hn
  have hh := mem_algebraicClosure_iff.mpr hn
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hh
  obtain ⟨c,hc⟩ := mem_bot.mp hh
  have he : c • f j = f i := by
    rw [Algebra.smul_def,hc,div_mul_cancel₀ _ (hi.ne_zero j)]
  apply hi.notMem_span_image (s:={j}) (show i ∉ ({j} : Set ι) from hij)
  rw [← he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl,rfl⟩)

end Septic.Monodromy
