import Septic.MonodromyEqualizer
import Septic.MonodromyLift
import Septic.MonodromyFormRank

/-! Записка 53. §6. Данные сравнения на общем слое и восстановление равенства двух вложений по поточечной неподвижности образа. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}

variable {E : IntermediateField k M}
  {π : A7 ≃* (M ≃ₐ[E] M)} {z : E} {δ : Derivation k E E}
  {ρ : A7 →* (X ≃ₐ[k] X)} {N : IntermediateField k X} {n : ℕ}

variable {H V : Type} [Group H] [AddCommGroup V] [Module k V]
    {T : H →* (V ≃ₗ[k] V)} {g : H} {U : Submodule k V}

def ModelsPair (N : IntermediateField k X) (T : H →* (V ≃ₗ[k] V)) (g : H)
    (u v : M →ₐ[k] X) (π : A7 ≃* (M ≃ₐ[E] M))
    (d : Derivation k M M) (z : E) (U : Submodule k V) : Prop :=
  ∃ c : Comparison T g
    ((relative N).comp (sliceForms u π d z))
    ((relative N).comp (sliceForms v π d z)),
    ∀ x, x ∈ U ↔ ∃ w, c.restrict (relative N (sliceForms u π d z w)) = x

variable [CharZero k] [CharZero X] [CharZero M]
    (h : CurveField k M) (ha : Adapted d δ z) (hu : ∀ g a, ρ g (u a) = u (π g a))
    (hv : ∀ g a, ρ g (v a) = v (π g a))
    (hr : algebraicClosure N X = ⊥) (hn : Algebra.trdeg k N = n)
    (hf : ∀ g a, a ∈ N → ρ g a = a) (hm : ModelsPair N T g u v π d z U)
include h ha hu hv hr hn hf hm

theorem ModelsPair.comparison : HasComparison T g u v π d z := by
  obtain ⟨c,_⟩ := hm
  exact ⟨c.lift (relative N) (relative_sum h ha hu hv hr hn hf)⟩

theorem ModelsPair.detect [IsAlgClosed k] [IsGalois E M] :
    g ∈ fixes_image T U.subtype ↔ u = v := by
  obtain ⟨c,he⟩ := hm
  have hp : Compatible π u v := fun t => ⟨ρ t,hu t,hv t⟩
  rw [← relative_detect h ha hp hu hv hr hn hf]
  constructor
  · intro hm' w
    let a := c.restrict (relative N (sliceForms u π d z w))
    have ha : a ∈ U := (he a).mpr ⟨w,rfl⟩
    have hh : T g a = a := hm' ⟨a,ha⟩
    exact c.inj (Submodule.mem_sup_left ⟨w,rfl⟩)
      (Submodule.mem_sup_right ⟨w,rfl⟩) (hh.symm.trans (c.acts w))
  · intro hv' w
    obtain ⟨b,hb⟩ := (he w.val).mp w.property
    change T g w.val = w.val
    rw [← hb]
    exact (c.acts b).trans (congrArg c.restrict (hv' b).symm)

end Septic.Monodromy
