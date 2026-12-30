import Septic.TubeDiagonal
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Solvable

/-! Записка 36, §§7–8. Действие на метках после устранения внутреннего
действия и спуск эпиморфизма на образ в группе листов. -/
namespace Septic.Tube

variable {P H : Type} [Group P] [Group H]

/-- Факторизация через фактический образ p, без сюръективности на H. -/
theorem descend (p : P →* H) (q : P →* A7) (hq : Function.Surjective q)
    (hk : p.ker ≤ q.ker) :
    ∃ r : p.range →* A7, Function.Surjective r ∧ ∀ x, r (p.rangeRestrict x) = q x := by
  obtain ⟨s,hs⟩ := p.rangeRestrict_surjective.hasRightInverse
  have he : p.rangeRestrict.ker ≤ q.ker := by rwa [MonoidHom.ker_rangeRestrict]
  let r := p.rangeRestrict.liftOfRightInverseAux s hs q he
  have hr (x : P) : r (p.rangeRestrict x) = q x :=
    p.rangeRestrict.liftOfRightInverseAux_comp_apply s hs q he x
  refine ⟨r,?_,hr⟩
  intro g
  obtain ⟨x,rfl⟩ := hq g
  exact ⟨_,hr x⟩

theorem kernel_dichotomy {M : Type} [Monoid M] (p : P →* M) (q : P →* A7) (hq : Function.Surjective q) :
    p.ker ≤ q.ker ∨ Function.Surjective (q.comp p.ker.subtype) := by
  letI := simple_A7
  rcases ((MonoidHom.normal_ker p).map q hq).eq_bot_or_eq_top with h|h
  · exact Or.inl (p.ker.map_eq_bot_iff.mp h)
  right
  intro a
  obtain ⟨x,hx,he⟩ : a ∈ p.ker.map q := h.symm ▸ Subgroup.mem_top _
  exact ⟨⟨x,hx⟩,he⟩

/-- §7. Критерий для одной орбиты, применимый и к совокупному
внутреннему действию после выбора подгруппы, сохраняющей орбиты. -/
theorem kill_internal (ρ : P →* H) (q : P →* A7) (hq : Function.Surjective q)
    (h : ∀ r : ρ.range →* A7, ¬ Function.Surjective r) :
    Function.Surjective (q.comp ρ.ker.subtype) := by
  refine (kernel_dichotomy ρ q hq).resolve_left ?_
  intro hk
  obtain ⟨r,hr,_⟩ := descend ρ q hq hk
  exact h r hr

theorem no_solvable_factor [IsSolvable H] (r : H →* A7) :
    ¬ Function.Surjective r := by
  intro hr
  letI := simple_A7
  have h := IsSimpleGroup.comm_iff_isSolvable.mpr (solvable_of_surjective hr)
  obtain ⟨x,hx⟩ := exists_ne (1 : A7)
  have hc : x ∈ Subgroup.center A7 := Subgroup.mem_center_iff.mpr (fun y => h y x)
  rw [alternatingGroup.center_eq_bot (by simp [Label]),Subgroup.mem_bot] at hc
  exact hx hc

theorem kill_solvable (ρ : P →* H) [IsSolvable ρ.range] (q : P →* A7)
    (hq : Function.Surjective q) :
    Function.Surjective (q.comp ρ.ker.subtype) :=
  kill_internal ρ q hq no_solvable_factor

/-- §8. Заключение теоремы 5 для образа Π' в H. -/
theorem centralizer_factor (p : P →* H) (T : H) (hc : ∀ x, Commute (p x) T)
    (q : P →* A7) (hq : Function.Surjective q) (hk : p.ker ≤ q.ker) :
    p.range ≤ Subgroup.centralizer {T} ∧
      ∃ r : p.range →* A7, Function.Surjective r ∧ ∀ x, r (p.rangeRestrict x) = q x := by
  refine ⟨?_,descend p q hq hk⟩
  rintro _ ⟨x,rfl⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr (hc x).eq

end Septic.Tube
