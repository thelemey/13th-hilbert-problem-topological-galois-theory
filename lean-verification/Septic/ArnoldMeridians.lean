import Mathlib.GroupTheory.Index

/-! Записка 01, §4. Групповая факторизация после теоремы
Зариского–Лефшеца. J не обязана быть нормальной. -/
namespace Septic.ArnoldMeridians

variable {P B S : Type} [Group P] [Group B] [Group S]

/-- Изоморфизм группы листа с исходной подгруппой кос. -/
def sheet (e : P ≃* B) (J : Subgroup B) : J ≃* J.comap e.toMonoidHom where
  toFun x := ⟨e.symm x, show e (e.symm x) ∈ J by rw [e.apply_symm_apply]; exact x.property⟩
  invFun x := ⟨e x,x.property⟩
  left_inv x := Subtype.ext (e.apply_symm_apply x)
  right_inv x := Subtype.ext (e.symm_apply_apply x)
  map_mul' x y := Subtype.ext (map_mul e.symm (x : B) (y : B))

theorem factor (e : P ≃* B) (J : Subgroup B) (ρ : B →* S) :
    (J.comap e.toMonoidHom).index = J.index ∧
    ((ρ.comp e.toMonoidHom).comp (J.comap e.toMonoidHom).subtype).comp
      (sheet e J).toMonoidHom = ρ.comp J.subtype := by
  refine ⟨J.index_comap_of_surjective (f := e.toMonoidHom) e.surjective,?_⟩
  apply MonoidHom.ext
  intro x
  exact congrArg ρ (e.apply_symm_apply (x : B))

def First {G : Type} [Group G] (J : Subgroup G) (a : G) (n : ℕ) : Prop :=
  0 < n ∧ a^n ∈ J ∧ ∀ m : ℕ, 0 < m → m < n → a^m ∉ J

theorem first_exists {J : Subgroup B} (h : J.index ≠ 0) (a : B) :
    ∃ n, n ≤ J.index ∧ First J a n := by
  classical
  have hex := Subgroup.exists_pow_mem_of_index_ne_zero h a
  obtain ⟨hp,hl,hm⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,hl,hp,hm,?_⟩
  intro m h0 hlt hmem
  exact Nat.find_min hex hlt ⟨h0,Nat.le_trans (Nat.le_of_lt hlt) hl,hmem⟩

theorem membership (e : P ≃* B) (J : Subgroup B) (a : P) (n : ℕ) :
    a^n ∈ J.comap e.toMonoidHom ↔ e a ^ n ∈ J := by
  change e (a^n) ∈ J ↔ _
  rw [map_pow]

theorem first_iff (e : P ≃* B) (J : Subgroup B) (a : P) (n : ℕ) :
    First (J.comap e.toMonoidHom) a n ↔ First J (e a) n := by
  simp only [First, membership]

/-- Для каждого сопряжённого положительного меридиана одновременно
согласованы минимальная степень и сам элемент фундаментальной группы. -/
theorem meridian (e : P ≃* B) {J : Subgroup B} (h : J.index ≠ 0)
    (u : P) (b : B) :
    ∃ n, n ≤ J.index ∧ First J (b*e u*b⁻¹) n ∧
      First (J.comap e.toMonoidHom) (e.symm b*u*(e.symm b)⁻¹) n ∧
      e ((e.symm b*u*(e.symm b)⁻¹)^n) = (b*e u*b⁻¹)^n := by
  obtain ⟨n,hl,hn⟩ := first_exists h (b*e u*b⁻¹)
  have he : e (e.symm b*u*(e.symm b)⁻¹) = b*e u*b⁻¹ := by
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply]
  refine ⟨n,hl,hn,?_,?_⟩
  · rw [first_iff,he]
    exact hn
  · rw [map_pow,he]

end Septic.ArnoldMeridians
