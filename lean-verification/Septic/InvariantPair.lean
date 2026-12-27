import Septic.InvariantCross
import Septic.SecondPencil

/-! Записка 44, §9. Два инварианта, независимые над полем
исходных точек. Если все инварианты алгебраичны над базой с одной
добавленной функцией, то и p,q алгебраичны над ней. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F Ω] [Algebra B Ω]
    {A : IntermediateField F Ω} {x : Label → Ω} {p q : Ω}

theorem critical_descent {y : Label → Ω} {v : Ω}
    (hv : IsAlgebraic (crossField A y) v)
    (hb : ∀ a : A, IsAlgebraic B (a : Ω))
    (hi : ∀ a ∈ invariantCross F y, IsAlgebraic B a) : IsAlgebraic B v := by
  apply algebraic_adjoin_of hb _ hv
  rintro _ ⟨i,rfl⟩
  exact transport_algebraic (RingHom.id Ω) (fun a => hi _ a.property)
    (normalized_algebraic F y i)

theorem invariant_pair [CharZero Ω] (hx : Function.Injective x) (hm : ∀ i, x i ∈ A)
    (hp : Transcendental A p) (hq : Transcendental A⟮p⟯ q)
    (hy : Function.Injective (criticalImage p q x)) :
    let I := invariantCross F (criticalImage p q x)
    ∃ f ∈ I, ∃ g ∈ I, AlgebraicIndependent A ![f,g] := by
  intro I
  obtain ⟨hu,hv⟩ := critical_relative hx hm hp hq hy
  have he : ∃ f ∈ I, Transcendental A f := by
    by_contra hn
    apply hp
    apply critical_descent hu (fun a => isAlgebraic_algebraMap a)
    exact fun a ha => Classical.byContradiction fun hh => hn ⟨a,ha,hh⟩
  obtain ⟨f,hf,ht⟩ := he
  have hd : ∃ g ∈ I, Transcendental A⟮f⟯ g := by
    by_contra hn
    have hc (a : A) : IsAlgebraic A⟮f⟯ (a : Ω) :=
      algebraic_mem_of (A⟮f⟯.algebraMap_mem a)
    have hi : ∀ a ∈ I, IsAlgebraic A⟮f⟯ a :=
      fun a ha => Classical.byContradiction fun hh => hn ⟨a,ha,hh⟩
    have ha := critical_descent hu hc hi
    have hb := critical_descent hv hc hi
    have he' : IsAlgebraic A⟮p⟯ f := by
      by_contra he''
      exact exchange_transcendental hp he'' ha
    apply hq
    exact algebraic_adjoin_of (fun a => algebraic_mem_of (A⟮p⟯.algebraMap_mem a))
      (by rintro _ rfl; exact he') hb
  obtain ⟨g,hg,hg'⟩ := hd
  exact ⟨f,hf,g,hg,free_pair_reversed (independent_pair_iff.mpr ⟨ht,hg'⟩)⟩

end Septic
