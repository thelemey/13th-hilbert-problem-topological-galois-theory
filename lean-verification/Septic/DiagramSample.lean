import Septic.DiagramPencil

/-! Записка 47, §§5–6. Свидетели над полем из 1009 элементов.
Струя хранит значение и три первые производные. Все приведённые
координаты проверяются подстановкой в исходные уравнения. -/
namespace Septic.Diagram.Sample

abbrev F := ZMod 1009
abbrev J := TrivSqZeroExt F (Fin 3 → F)

set_option maxRecDepth 4096 in
instance prime : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

scoped instance jetDecidable : DecidableEq J := fun x y =>
  decidable_of_iff (x.fst = y.fst ∧ ∀ j, x.snd j = y.snd j)
    ⟨fun h => TrivSqZeroExt.ext h.1 (funext h.2),fun h => by rw [h];simp⟩

def jet (x a b c : F) : J := (x,![a,b,c])

def roots : Fin 7 → J :=
  ![jet 132 229 361 362, jet 229 80 181 296, jet 275 791 190 973, jet 282 701 49 61, jet 643 205 730 803, jet 708 510 300 770, jet 758 511 207 771]

def targets : Fin 7 → F :=
  ![45, 2, 52, 66, 42, 51, 68]

def leftForm : Form J :=
  ![![jet 283 89 1000 967, jet 782 294 683 484, jet 791 348 440 839],
    ![jet 830 195 620 766, jet 329 552 506 934, jet 753 102 512 43],
    ![jet 83 967 785 512, jet 1 0 0 0, jet 0 0 0 0]]

def rightForm : Form J :=
  ![![jet 149 57 35 427, jet 237 255 170 699, jet 753 205 640 999],
    ![jet 75 115 500 363, jet 202 573 396 722, jet 749 170 152 542],
    ![jet 567 495 263 232, jet 0 0 0 0, jet 1 0 0 0]]

def leftInverse : Fin 7 → Fin 7 → F :=
  ![![632, 776, 136, 909, 927, 953, 713],
    ![900, 988, 639, 846, 269, 363, 31],
    ![631, 54, 452, 476, 487, 500, 427],
    ![527, 82, 117, 151, 860, 137, 144],
    ![140, 345, 540, 104, 167, 841, 890],
    ![998, 51, 234, 1004, 326, 167, 247],
    ![3, 839, 721, 613, 311, 676, 873]]

def eighthX : J :=
  jet 404 943 239 66

def eighthT : J :=
  jet 590 543 85 983

def branches : Row J :=
  ![jet 222 40 360 255, jet 307 46 590 631, jet 324 101 820 571]

def forms : Fin 3 → Form J :=
  ![![![jet 64 541 861 568, jet 928 799 645 171, jet 463 303 919 942],
    ![jet 327 473 387 586, jet 777 632 707 838, jet 546 199 187 590],
    ![jet 841 349 951 855, jet 1 0 0 0, jet 222 40 360 255]],
    ![![jet 621 226 773 59, jet 893 689 993 375, jet 901 48 475 700],
    ![jet 648 608 606 110, jet 794 99 107 936, jet 644 981 730 359],
    ![jet 604 421 348 688, jet 1 0 0 0, jet 307 46 590 631]],
    ![![jet 127 309 323 396, jet 886 906 880 56, jet 585 552 907 755],
    ![jet 914 634 122 772, jet 192 770 831 81, jet 260 670 18 957],
    ![jet 153 670 23 882, jet 1 0 0 0, jet 324 101 820 571]]]

def quartics : Fin 3 → Fin 5 → J :=
  ![![jet 32 853 936 1000, jet 522 640 121 950, jet 425 110 509 191, jet 397 242 218 655, jet 862 497 814 367],
    ![jet 217 172 263 753, jet 451 570 830 427, jet 39 893 324 14, jet 910 288 648 938, jet 913 483 749 781],
    ![jet 469 592 733 861, jet 610 822 978 557, jet 262 323 849 108, jet 708 264 143 60, jet 486 166 95 796]]

def jValues : Row J :=
  ![jet 214 201 852 599, jet 179 430 911 966, jet 954 641 651 237]

def muValues : Row J :=
  ![jet 332 121 919 848, jet 277 287 637 283, jet 835 413 439 660]

def sCoords : Fin 3 → Fin 2 → J :=
  ![![jet 771 959 738 425, jet 154 965 848 187],
    ![jet 657 198 893 540, jet 411 302 260 141],
    ![jet 99 526 682 560, jet 673 405 520 988]]

def rCoords : Fin 3 → Fin 2 → J :=
  ![![jet 304 398 676 704, jet 481 296 618 611],
    ![jet 100 56 750 727, jet 115 10 748 907],
    ![jet 435 421 190 937, jet 615 906 590 277]]

def t (i : Fin 7) : J := TrivSqZeroExt.inl (targets i)

theorem septic_roots : ∀ i,
    (roots i)^7 + jet 1 1 0 0 * (roots i)^3 + jet 1 0 1 0 * (roots i)^2 +
      jet 169 0 0 1 * roots i + 1 = 0 := by
  decide +kernel

theorem simple_septic : ∀ i, 7*(roots i).fst^6+3*(roots i).fst^2+2*(roots i).fst+169 ≠ 0 :=
  by decide +kernel

theorem distinct_roots : ∀ i j, i ≠ j → (roots i).fst ≠ (roots j).fst := by decide +kernel

theorem distinct_targets : ∀ i j, i ≠ j → targets i ≠ targets j := by decide +kernel

end Septic.Diagram.Sample
