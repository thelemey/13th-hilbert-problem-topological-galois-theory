import Septic.SheetsSeven

/-! Записка 38, §6. Ядро действия на парах и его образ при эпиморфизме. -/
namespace Septic.Sheets
open Equiv

variable {P Ω : Type} [Group P]

/-- В ядре перестановка на каждой паре либо тождественна, либо совпадает
с T. Предполагаются лишь это свойство и коммутирование с T. -/
theorem kernel_commutes {T : Perm Ω} {a b : Perm Ω}
    (ha : ∀ i, a i = i ∨ a i = T i) (hb : ∀ i, b i = i ∨ b i = T i)
    (hca : Commute a T) (hcb : Commute b T) : a * b = b * a := by
  apply Equiv.ext
  intro i
  have ea : a (T i) = T (a i) := Equiv.congr_fun hca.eq i
  have eb : b (T i) = T (b i) := Equiv.congr_fun hcb.eq i
  change a (b i) = b (a i)
  rcases ha i with ha|ha <;> rcases hb i with hb|hb <;> simp only [ha,hb,ea,eb]

/-- Сюръекция на A₇ дана для P, а не для её образа на парах. -/
theorem pairs (T : Perm Ω) (p : P →* Perm Ω) (hp : Function.Injective p)
    (hc : ∀ x, Commute (p x) T)
    (a : P →* Perm Label) (ha : ∀ x, a x = 1 → ∀ i, p x i = i ∨ p x i = T i)
    (q : P →* A7) (hq : Function.Surjective q) :
    a.range = alternatingGroup Label ∧ a.ker = q.ker := by
  have hcomm : ∀ x y : a.ker, x*y = y*x := by
    intro x y
    apply Subtype.ext
    apply hp
    rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
    exact kernel_commutes (ha _ (MonoidHom.mem_ker.mp x.property))
      (ha _ (MonoidHom.mem_ker.mp y.property)) (hc _) (hc _)
  letI : IsSolvable a.ker := isSolvable_of_comm hcomm
  have hk := (Tube.kernel_dichotomy a q hq).resolve_right (Tube.no_solvable_factor _)
  obtain ⟨r,hr,he⟩ := Tube.descend a q hq hk
  have heq := image_eq_A7 _ r hr
  have hi : Function.Injective r := by
    have h : ∀ r' : a.range →* A7, Function.Surjective r' → Function.Injective r' := by
      rw [heq]
      intro r' h'
      exact Finite.injective_iff_surjective.mpr h'
    exact h r hr
  refine ⟨heq,le_antisymm hk ?_⟩
  intro x hx
  have hx' : a.rangeRestrict x = 1 := hi (by rw [he,MonoidHom.mem_ker.mp hx,map_one])
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val hx')

end Septic.Sheets
