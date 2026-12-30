import Septic.CyclicCaps

/-! Записка 34, таблица §4. Независимый расчёт непосредственно
по формулам для цикловых типов. В разбиениях сохраняем единицы.
Все слагаемые с делителем e умножаем на |G| до деления. -/
namespace Septic.CyclicTarget.Table
open Price

def types (n : ℕ) (alt : Bool) :=
  (shapes n n n).filter fun p => decide ((alt = true → evenShape p) ∧ 1 < joinOrders p)

def power (p : List ℕ) (i : ℕ) :=
  (p.flatMap fun d => List.replicate (Nat.gcd i d) (d / Nat.gcd i d)).insertionSort (· ≤ ·)

def powers (p : List ℕ) :=
  (List.range (joinOrders p - 1)).map fun i => power p (i+1)

/-- Каждый цикл длины d даёт множитель d и число циклов
той же длины, ещё не удалённых из списка, включая его самого. -/
def symmetric : List ℕ → ℕ
  | [] => 1
  | d :: p => d * (p.count d + 1) * symmetric p

def central (alt : Bool) (p : List ℕ) :=
  if alt && !(p.eraseDups.length == p.length && p.all (fun d => d % 2 == 1)) then symmetric p / 2 else symmetric p

def scaled (b : ℕ) (alt : Bool) (p q : List ℕ) :=
  (b / joinOrders q) * ((powers p).map fun r =>
    central alt r * (powers q).count r).sum

def weight (b : ℕ) (alt : Bool) (xs : List (List ℕ)) (p : List ℕ) (e : ℕ) :=
  ((xs.filter fun q => joinOrders q == e).map (scaled b alt p)).foldl max 0

def admissible (B : Bounds) :=
  (shortLists B.orders).filter fun es =>
    let s := defects B.size es
    decide (2*B.size + 270 ≤ s ∧ s ≤ 2*B.size + 538 ∧ s % 2 = 0)

def margin (B : Bounds) (alt : Bool) (xs : List (List ℕ)) (es p : List ℕ) :=
  B.size * (defects B.size es - 2*B.size + 2*joinOrders p) -
    (es.map (weight B.size alt xs p)).sum

def compute (B : Bounds) (n : ℕ) (alt : Bool) :=
  let ss := admissible B
  let xs := types n alt
  let entries := ss.flatMap fun es => xs.map (margin B alt xs es)
  (ss.length,entries.min?)

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

theorem row7 : compute limits7 7 true = (10,some (2520*246)) := by decide +kernel
theorem rowS : compute limitsS 7 false = (5,some (5040*108)) := by decide +kernel
theorem row8 : compute limits8 8 true = (1,some (20160*204)) := by decide +kernel

end Septic.CyclicTarget.Table
