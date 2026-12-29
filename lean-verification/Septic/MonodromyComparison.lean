import Septic.MonodromyOperator
import Septic.GenusForms

/-! Записка 53. Удвоение оценки с помощью полулинейного сопряжения. Абстрактная линейная алгебра. -/
namespace Septic.Monodromy
open Module
open scoped Classical
variable {k V W Z : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z]

structure Conjugate (U U' : Submodule k V) where
  scalar : k ≃+* k
  op : V →+ V
  inj : Function.Injective op
  semi : ∀ a x, op (a • x) = scalar a • op x
  into : ∀ x ∈ U, op x ∈ U'
  separate : Disjoint U U'

variable {U U' S : Submodule k V}

theorem Conjugate.double [FiniteDimensional k V] [FiniteDimensional k W]
    (c : Conjugate U U') (hs : ∀ x ∈ S, c.op x ∈ S)
    (j : W →ₗ[k] V) (hj : Function.Injective j) (hu : ∀ w, j w ∈ U) (hi : ∀ w, j w ∈ S) :
    2 * finrank k W ≤ finrank k S := by
  let B := finBasis k W
  let f := j ∘ B
  have hf : LinearIndependent k f := B.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr hj)
  have hg := hf.map_of_surjective_injectiveₛ c.scalar c.op c.scalar.surjective c.inj c.semi
  have hd : Disjoint (Submodule.span k (Set.range f))
      (Submodule.span k (Set.range (c.op ∘ f))) := by
    refine c.separate.mono (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact hu _
    · rintro _ ⟨i,rfl⟩
      exact c.into _ (hu _)
  let t := Sum.elim f (c.op ∘ f)
  have ht (i) : t i ∈ S := by
    cases i with
    | inl i => exact hi _
    | inr i => exact hs _ (hi _)
  let b := fun i => (⟨t i,ht i⟩ : S)
  have hb : LinearIndependent k b := LinearIndependent.of_comp S.subtype (hf.sum_type hg hd)
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using hb.fintype_card_le_finrank

end Septic.Monodromy

/-! Записка 53. Как сравнение двух обратных образов с действием на конечной части даёт оценку ранга. -/
namespace Septic.Monodromy
open Module
open scoped Classical
variable {k V W Z : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z]

variable {H : Type} [Group H] {U U' : Submodule k V} {ρ : H →* (V ≃ₗ[k] V)}

structure Comparison (ρ : H →* (V ≃ₗ[k] V)) (g : H) (A B : W →ₗ[k] Z) where
  positive : Submodule k V
  negative : Submodule k V
  conj : Conjugate positive negative
  compat : ∀ x, conj.op (ρ g x) = ρ g (conj.op x)
  restrict : Z →ₗ[k] V
  inj : Set.InjOn restrict (↑(LinearMap.range A ⊔ LinearMap.range B) : Set Z)
  hol : ∀ x ∈ LinearMap.range A ⊔ LinearMap.range B, restrict x ∈ positive
  acts : ∀ w, ρ g (restrict (A w)) = restrict (B w)

theorem Comparison.bound [FiniteDimensional k V] [FiniteDimensional k W]
    {A B : W →ₗ[k] Z} {g : H} (c : Comparison ρ g A B) :
    2 * finrank k (LinearMap.range (A-B)) ≤ defect ρ g := by
  let S := LinearMap.range (changeMap ρ g)
  let R := LinearMap.range (A-B)
  let j := c.restrict.comp R.subtype
  have hr (x : R) : x.val ∈ LinearMap.range A ⊔ LinearMap.range B := by
    obtain ⟨w,hw⟩ := x.property
    rw [← hw,LinearMap.sub_apply]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨w,rfl⟩) (Submodule.mem_sup_right ⟨w,rfl⟩)
  have hj : Function.Injective j := fun x y he => Subtype.ext (c.inj (hr x) (hr y) he)
  refine c.conj.double (S:=S) ?_ j hj (fun x => c.hol _ (hr x)) ?_
  · rintro _ ⟨v,rfl⟩
    exact ⟨c.conj.op v,by simp only [changeMap,LinearMap.sub_apply,
      LinearMap.id_apply,LinearEquiv.coe_coe,map_sub,c.compat]⟩
  · intro x
    obtain ⟨w,hw⟩ := x.property
    refine ⟨-c.restrict (A w),?_⟩
    change ρ g (-c.restrict (A w)) - -c.restrict (A w) = c.restrict x.val
    rw [← hw,LinearMap.sub_apply,map_sub,map_neg,c.acts]
    abel

end Septic.Monodromy
