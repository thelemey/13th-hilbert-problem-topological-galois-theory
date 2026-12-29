import Septic.NinetyEvaluation
import Septic.FixedCross

/-! Записка 52. Согласованное действие возвращает новые корни в поля соответствующих старых корней. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {z : Ω}

variable {T : IntermediateField E Ω} [IsGalois E T] {w : Label → Ω}
    {X : Label → T} {l : k} {s : labelField k w}

theorem paired_labels (π : A7 ≃* (T ≃ₐ[E] T)) (hp : PermutesSeven π X)
    (hx : ∀ i, (X i).val = x i) (hi : Function.Injective x) (ha : PairedAction E x w)
    (hw : labelField k w ≤ T.restrictScalars k) :
    ∃ W : Label → T, (∀ i, (W i).val = w i) ∧ PermutesSeven π W := by
  letI : Normal E T := IsGalois.to_normal
  let W : Label → T := fun i => ⟨_,hw (subset_adjoin k _ (Set.mem_range_self i))⟩
  refine ⟨W,fun _ => rfl,fun g i => ?_⟩
  obtain ⟨σ,hσ,hτ⟩ := ha g
  obtain ⟨a,he⟩ := π.surjective (σ.restrictNormal T)
  have he' : a = g := by
    apply Subtype.ext
    apply Equiv.ext
    intro b
    have hh := σ.restrictNormal_commutes T (X b)
    rw [← he,hp] at hh
    apply hi
    change x (a • b) = x (g • b)
    exact (hx _).symm.trans (hh.trans ((congrArg σ (hx b)).trans (hσ b)))
  subst a
  rw [he]
  exact Subtype.ext ((σ.restrictNormal_commutes T (W i)).trans (hτ i))

theorem one_root (π : A7 ≃* (T ≃ₐ[E] T)) (hp : PermutesSeven π X)
    (hx : ∀ i, (X i).val = x i) (hi : Function.Injective x) (ha : PairedAction E x w)
    (hw : labelField k w ≤ T.restrictScalars k) (m : Model l s (labelIn k w)) (i : Label) :
    w i ∈ E⟮x i⟯ ∧ w i ∉ E ∧ f (algebraMap k Ω l) (w i) ∈ E := by
  obtain ⟨W,hW,hπ⟩ := paired_labels π hp hx hi ha hw
  have hn : w i ∉ E := by
    intro h
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨g,hg⟩ := moveLabel i j
    obtain ⟨σ,_,hσ⟩ := ha g
    have he := hσ i
    rw [hg] at he
    exact hj (m.inj (Subtype.ext (he.symm.trans (σ.commutes (⟨w i,h⟩ : E)))))
  have hX : Function.Injective X := by
    intro a b h
    apply hi
    rw [← hx,← hx,h]
  refine ⟨?_,hn,?_⟩
  · letI := Finite.of_equiv A7 π.toEquiv
    letI := IsGalois.finiteDimensional_of_finite E T
    have hh : W i ∈ E⟮X i⟯ := by
      rw [← IsGalois.fixedField_fixingSubgroup E⟮X i⟯,fixing_simple,mem_fixedField_iff]
      intro σ
      obtain ⟨g,rfl⟩ := π.surjective σ
      intro hg
      rw [hπ,hX ((hp g i).symm.trans hg)]
    have hl : E⟮X i⟯ ≤ E⟮x i⟯.comap T.val := by
      apply adjoin_simple_le_iff.mpr
      change (X i).val ∈ E⟮x i⟯
      rw [hx]
      exact mem_adjoin_simple_self E (x i)
    rw [← hW]
    exact hl hh
  · let t : T := ⟨_,hw s.property⟩
    have ht (a : Label) : f (algebraMap k T l) (W a) = t := by
      apply T.val.injective
      refine (map_f T.val.toRingHom _ _).trans ?_
      change f (algebraMap k Ω l) (W a).val = s.val
      rw [hW]
      exact congrArg Subtype.val (root m.eqn a)
    have hfix (g : A7) : π g t = t := by
      calc
        π g t = π g (f (algebraMap k T l) (W i)) := congrArg (π g) (ht i).symm
        _ = f (π g (algebraMap k T l)) (π g (W i)) := map_f (π g).toRingEquiv.toRingHom _ _
        _ = t := by
          have he : π g (algebraMap k T l) = algebraMap k T l :=
            ((π g).restrictScalars k).commutes l
          rw [he,hπ,ht]
    have hh := ((fixed_intersection (D:=⊤) π t).mpr ⟨True.intro,hfix⟩).1
    have hv : f (algebraMap k Ω l) (w i) = t.val := congrArg Subtype.val (root m.eqn i)
    rwa [hv]

end Septic.Ninety
