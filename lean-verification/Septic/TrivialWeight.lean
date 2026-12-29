import Septic.SevenNormalizer

/-! Записка 50. Отсутствие нетривиальных одномерных характеров группы A₇. -/
namespace Septic.Descent
open scoped Classical

theorem trivial_weight {G : Type} [CommGroup G] (f : A7 →* G) (s : A7) : f s = 1 := by
  letI := simple_A7
  have hker : f.ker.Normal := inferInstance
  rcases hker.eq_bot_or_eq_top with h|h
  · have hi := (MonoidHom.ker_eq_bot_iff f).mp h
    obtain ⟨g,r,_,hn,hr⟩ := seven_normalizer
    have hh : r*g = g*r := hi (by rw [map_mul,map_mul,mul_comm])
    rw [hh,sq] at hr
    exact (hn (mul_left_cancel (a := g) (show g*g = g*1 by
      rw [mul_one];exact (mul_right_cancel hr).symm))).elim
  exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top s)

theorem weight_one {R : Type} [CommMonoid R] (f : A7 → R)
    (he : f 1 = 1) (hm : ∀ g r, f (g*r) = f g * f r) (s : A7) : f s = 1 := by
  let φ : A7 →* Rˣ :=
    { toFun := fun g => ⟨f g,f g⁻¹,by rw [← hm,mul_inv_cancel,he],
        by rw [← hm,inv_mul_cancel,he]⟩
      map_one' := Units.ext he
      map_mul' := fun g r => Units.ext (hm g r) }
  exact congrArg Units.val (trivial_weight φ s)

end Septic.Descent
