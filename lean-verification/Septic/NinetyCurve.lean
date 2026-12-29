import Septic.NinetyExtension
import Septic.NinetyLabels

/-! Записка 52. Построение кривой разложения над произвольными алгебраически замкнутыми константами характеристики нуль. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

structure Model (l : k) (s : M) (z : Label → M) : Prop where
  parameter : Parameter l
  trans : Transcendental k s
  inj : Function.Injective z
  eqn : sevenPolynomial z = poly (algebraMap k M l) s
  gen : adjoin k (Set.range z) = ⊤

theorem Model.properties [CharZero k] [CharZero M] [IsAlgClosed k]
    (m : Model l s z) :
    CurveField k M ∧ IsGalois k⟮s⟯ M ∧ finrank k⟮s⟯ M = 2520 ∧
      ∃ ρ : A7 ≃* (M ≃ₐ[k⟮s⟯] M), ∀ g i, ρ g (z i) = z (g • i) :=
  extension m.parameter m.trans m.inj m.eqn m.gen

theorem construct [CharZero M] [IsAlgClosed M] (hl : Parameter l)
    (hs : Transcendental k s) :
    ∃ (L : IntermediateField k M) (t : L) (u : Label → L), (t : M) = s ∧ Model l t u := by
  obtain ⟨z,hi,hp⟩ := labels hl hs
  let L := labelField k z
  let u := labelIn k z
  let t := f (algebraMap k L l) (u 0)
  have he : (t : M) = s := root hp 0
  have ht : Transcendental k t := fun ha => hs (he ▸ ha.algHom L.val)
  have hu : Function.Injective u := fun _ _ he => hi (congrArg L.val he)
  have hr (i : Label) : f (algebraMap k L l) (u i) = t :=
    L.val.injective ((root hp i).trans he.symm)
  exact ⟨L,t,u,he,hl,ht,hu,factor hu hr,labelIn_generate k z⟩

end Septic.Ninety
