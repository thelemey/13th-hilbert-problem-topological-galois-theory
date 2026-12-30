import Septic.SignBinary

/-! Записка 48, §6. Единственность согласованного класса при любом ранге.
Для отношения двух систем знаков достаточно инвариантности его класса
при одном семицикле. Никаких ограничений на логарифмический ранг нет. -/
namespace Septic.SignBinary

def equivalent (v w : Word) := v = w ∨ v = add w one

theorem fixed_class (v : Word) (h : equivalent (rot v) v) :
    v = zero ∨ v = one := by
  have hp := (transversal v).2.2.2.1
  have hr : rot (project v) = project v := hp.symm.trans ((fibers _ _).mpr h)
  have hc (w : Word) (he : rot w = w) : adjacent w := by
    cases w with
    | bits a b c d e f g =>
      revert a b c d e f g
      decide +kernel
  have hw := hc _ hr
  apply (transversal v).2.2.1.mp
  apply cyclic _ (transversal v).1 hw <;> simp only [hr,hw]

theorem unique (v w : Word) (h : equivalent (rot (add v w)) (add v w)) :
    equivalent v w := by
  apply (fibers v w).mp
  have he : project (add v w) = zero :=
    (transversal _).2.2.1.mpr (fixed_class _ h)
  rw [linear] at he
  have hx (x y : Word) : add x y = zero → x = y := by
    cases x; cases y
    simp [add,zero,constant]
  exact hx _ _ he

/-- Обе системы допускают один и тот же сдвиг знаков от подъёма
перестановки. Общий знак каждой из них может быть своим. -/
theorem same_lift (v w t : Word)
    (hv : equivalent (rot v) (add v t)) (hw : equivalent (rot w) (add w t)) :
    equivalent v w := by
  have hh : rot (add v w) = add (rot v) (rot w) := by cases v; cases w; rfl
  have hx (x y z : Word) : add (add x z) (add y z) = add x y := by
    have hc : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide
    cases x; cases y; cases z
    simp only [add,hc]
  apply unique
  apply (fibers _ _).mp
  rw [hh,linear,(fibers _ _).mpr hv,(fibers _ _).mpr hw,← linear,hx]

end Septic.SignBinary
