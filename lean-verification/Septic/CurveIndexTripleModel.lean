import Septic.CurveIndexTripleBoundary
import Septic.CurveIndexHookAlternative

/-! Записка 04. §6. Возврат от индуцирования к представлению на исходном пространстве. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}
open Equiv.Perm
variable {ρ : Perm (Fin 7) →* Module.End k V} {v : V}

noncomputable def renumber (a : ℤˣ) : Alt 7 ≃* Alt 7 :=
  MulEquiv.ofBijective (evenConj a) ⟨evenConj_inj a,Finite.surjective_of_injective (evenConj_inj a)⟩

structure Model (σ : Alt 7 →* Module.End k V) (b : Array3 V) : Prop extends SignedArray b where
  sum_zero : ∀ j l, ∑ i, b i j l = 0
  equivariant : ∀ (g : Alt 7) i j l, σ g (b i j l) = b (g.val i) (g.val j) (g.val l)
  nonzero : b 4 5 6 ≠ 0

theorem triple_model (σ : Alt 7 →* Module.End k V)
    {x : ℤˣ → V} (hx : x ≠ 0) (h : HookVector (induce σ) x) :
    ∃ (e : Alt 7 ≃* Alt 7) (b : Array3 V), Model (σ.comp e.toMonoidHom) b := by
  obtain ⟨a,ha⟩ := nonzero_at hx
  let c := triple (induce σ) x
  let b : Array3 V := fun i j l => c i j l a
  refine ⟨renumber a,b,⟨⟨fun i j l hn => congrFun (h.signs.repeats i j l hn) a,
    fun i j l => congrFun (h.signs.swap12 i j l) a,
    fun i j l => congrFun (h.signs.swap23 i j l) a⟩,?_,?_,?_⟩⟩
  · intro j l
    have hh := congrFun (h.zero_sum j l) a
    rwa [Finset.sum_apply] at hh
  · intro g i j l
    have hh := congrFun (h.move g.val i j l) a
    change σ (factor a g.val) (c i j l (a*sign g.val)) = _ at hh
    rwa [mem_alternatingGroup.mp g.property,mul_one] at hh
  · have hh : c 4 5 6 = x := (h.tail 1).trans (by rw [map_one,Module.End.one_apply])
    exact (congrFun hh a).trans_ne ha

end Septic.CurveIndex
