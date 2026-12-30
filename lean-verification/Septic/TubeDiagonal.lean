import Septic.Simple

/-! Записка 36, §§7–8. Пустое семейство орбит и условие,
при котором можно выделить общий эпиморфизм. -/
namespace Septic.Tube
variable {H I : Type} [Group H]

/-- Групповое заключение леммы 4. Здесь H означает Π⁰,
а I нумерует орбиты центров с ненулевым вкладом. -/
def Common (f : I → H →* A7) : Prop :=
  ∃ (P : Subgroup H) (q : P →* A7), Function.Surjective q ∧
    ∀ i, ∃ σ : MulAut A7, ∀ x : P, f i x.val = σ (q x)

theorem no_common_of_comm {A : Type} [CommGroup A] (f : I → A →* A7) :
    ¬ Common f := by
  rintro ⟨P,q,hq,_⟩
  obtain ⟨x,hx⟩ := exists_ne (1 : A7)
  have hc : x ∈ Subgroup.center A7 := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := hq x
    obtain ⟨b,rfl⟩ := hq y
    rw [← map_mul,← map_mul,mul_comm]
  rw [alternatingGroup.center_eq_bot (by simp [Label]),Subgroup.mem_bot] at hc
  exact hx hc

/-- Проколотая трубка над аффинной прямой имеет группу ℤ.
При отсутствии слагаемых в (2) все требования к φᵢ выполнены. -/
theorem empty_counterexample :
    ∃ f : Empty → Multiplicative ℤ →* A7,
      (∀ i, Function.Surjective (f i)) ∧ ¬ Common f :=
  ⟨Empty.elim,fun i => i.elim,no_common_of_comm _⟩

/-- Свобода выбора Π⁰ внутри группы трубки здесь ничего не меняет. -/
theorem empty_subgroups (P : Subgroup (Multiplicative ℤ)) :
    ∃ f : Empty → P →* A7, (∀ i, Function.Surjective (f i)) ∧ ¬ Common f :=
  ⟨Empty.elim,fun i => i.elim,no_common_of_comm _⟩

theorem factor_aut (u v : H →* A7) (hu : Function.Surjective u)
    (hv : Function.Surjective v) (hle : u.ker ≤ v.ker) :
    ∃ σ : MulAut A7, ∀ x, v x = σ (u x) := by
  obtain ⟨s,hs⟩ := hu.hasRightInverse
  let e := u.liftOfRightInverseAux s hs v hle
  have he (x : H) : e (u x) = v x := u.liftOfRightInverseAux_comp_apply s hs v hle x
  have h : Function.Surjective e := by
    intro a
    obtain ⟨x,rfl⟩ := hv a
    exact ⟨u x,he x⟩
  exact ⟨MulEquiv.ofBijective e ⟨Finite.injective_iff_surjective.mpr h,h⟩,
    fun x => (he x).symm⟩

/-- На любом конечном наборе координат можно одновременно
реализовать каждый элемент с точностью до фиксированных автоморфизмов. -/
theorem simultaneous (f : I → H →* A7) (hf : ∀ i, Function.Surjective (f i))
    (s : Finset I) :
    ∃ σ : I → MulAut A7, ∀ g : A7, ∃ x : H, ∀ i ∈ s, f i x = σ i g := by
  classical
  letI := simple_A7
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => ⟨1,by simp⟩⟩
  | @insert a s ha ih =>
    obtain ⟨σ,hσ⟩ := ih
    let N (i : I) := (f i).ker
    let K := ⨅ i ∈ s, N i
    have hn (i : I) : (N i).Normal := MonoidHom.normal_ker _
    by_cases h : K ≤ (f a).ker
    · obtain ⟨i,hi,hle⟩ := factor_one (f a) (hf a) N hn s h
      obtain ⟨τ,hτ⟩ := factor_aut _ _ (hf i) (hf a) hle
      refine ⟨Function.update σ a ((σ i).trans τ),fun g => ?_⟩
      obtain ⟨x,hx⟩ := hσ g
      refine ⟨x,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self,hτ,hx _ hi];rfl
      rw [Function.update_of_ne (show j ≠ a from fun he => ha (he ▸ hj))]
      exact hx j hj
    have hk : K.Normal :=
      Subgroup.normal_iInf_normal fun i => Subgroup.normal_iInf_normal fun _ => hn i
    have ht : K.map (f a) = ⊤ :=
      (hk.map _ (hf a)).eq_bot_or_eq_top.resolve_left (mt K.map_eq_bot_iff.mp h)
    refine ⟨Function.update σ a 1,fun g => ?_⟩
    obtain ⟨x,hx⟩ := hσ g
    obtain ⟨y,hy,he⟩ : (f a x)⁻¹ * g ∈ K.map (f a) := ht.symm ▸ Subgroup.mem_top _
    refine ⟨x*y,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Function.update_self,map_mul,he,mul_inv_cancel_left];rfl
    have hy' : f j y = 1 := MonoidHom.mem_ker.mp
      ((show K ≤ N j from iInf₂_le j hj) hy)
    rw [Function.update_of_ne (show j ≠ a from fun he => ha (he ▸ hj)),
      map_mul,hy',mul_one,hx j hj]

theorem common_of_nonempty [Finite I] [Nonempty I]
    (f : I → H →* A7) (hf : ∀ i, Function.Surjective (f i)) : Common f := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨σ,hσ⟩ := simultaneous f hf Finset.univ
  let q := (σ i).symm.toMonoidHom.comp (f i)
  let P : Subgroup H :=
    { carrier := {x | ∀ j, f j x = σ j (q x)}
      one_mem' := fun j => by simp
      mul_mem' := fun {x y} hx hy j => by rw [map_mul,hx j,hy j,map_mul,map_mul]
      inv_mem' := fun {x} hx j => by rw [map_inv,hx j,map_inv,map_inv] }
  refine ⟨P,q.comp P.subtype,?_,fun j => ⟨σ j,fun x => x.property j⟩⟩
  intro g
  obtain ⟨x,hx⟩ := hσ g
  have he : q x = g := by
    change (σ i).symm (f i x) = g
    rw [hx _ (Finset.mem_univ _),MulEquiv.symm_apply_apply]
  have hp : x ∈ P := by
    intro j
    rw [he,hx _ (Finset.mem_univ _)]
  exact ⟨⟨x,hp⟩,he⟩

/-- В приложении к теореме 5 ненулевое собственное пространство
вкладывается в сумму по орбитам. Уже инъекция в произведение достаточна. -/
theorem common_of_injection [Finite I] (f : I → H →* A7)
    (hf : ∀ i, Function.Surjective (f i)) {V : Type} [Nontrivial V]
    {L : I → Type} (j : V → ∀ i, L i) (hj : Function.Injective j) : Common f := by
  have hi : Nonempty I := by
    by_contra hn
    obtain ⟨x,y,hxy⟩ := exists_pair_ne V
    exact hxy (hj (funext fun i => (hn ⟨i⟩).elim))
  exact common_of_nonempty f hf

end Septic.Tube
