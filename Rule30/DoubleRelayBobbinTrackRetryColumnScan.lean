import Rule30.DoubleRelayBobbinTrackRetryColumnLocal

/-! A single scan engine. Each transition is driven by the detector
at the just-finished appointment. A zero rule register measures
the original tape, without any allocated tape length or run bound. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Reader (Cursor)
set_option Elab.async false

structure Pass where
  plan : Nat → Plan
  table : Nat → Nat
  width : Nat
  start : Nat

structure Point where
  head : Cursor
  cutoff : Nat

variable (s : Pass) (q : Panel) (x : Row)

def points : Nat → Point
  | 0 => ⟨⟨0,s.width⟩,s.start⟩
  | n+1 =>
    let u := points n
    let b := issue q (s.plan n) (3*n) u.head.nominal u.cutoff x
    ⟨Reader.move q s.table (3*n) u.head b,
     finish q (s.plan n) (3*n) u.head.nominal u.cutoff⟩

def seen (n : Nat) :=
  let u := points s q x n
  issue q (s.plan n) (3*n) u.head.nominal u.cutoff x

def opening (n : Nat) :=
  let u := points s q x n
  release q (s.plan n) (3*n) u.head.nominal u.cutoff

theorem crossed (n : Nat) :
    (points s q x (n+1)).head=Reader.move q s.table (3*n) (points s q x n).head (seen s q x n) :=
  by rw [points];rfl

theorem separated (n : Nat) :
    (points s q x n).cutoff+period q (3*n)*(s.plan n).missed<opening s q x n ∧
    (points s q x (n+1)).cutoff=opening s q x n+q.distance (3*n+2)+2 := by
  exact ⟨ordered ..,by rw [points];rfl⟩

theorem later (n : Nat) : (points s q x n).cutoff<(points s q x (n+1)).cutoff := by
  obtain ⟨a,b⟩ := separated s q x n
  omega

theorem literal {n : Nat} {w : Word}
    (h : Ruler.frame x (points s q x n).head.nominal=q.deck (3*n) w) :
    seen s q x n=w.head? := result q _ _ _ _ h

variable (p : Nat → Plan)
def scan : Pass := ⟨p,fun _ => 0,0,0⟩

def count : Nat → Option Nat
  | 0 => if (seen (scan p) q x 0).isNone then some 0 else none
  | n+1 =>
    match count n with
    | some i => some i
    | none => if (seen (scan p) q x (n+1)).isNone then some (n+1) else none

theorem measured (w : Word) (n : Nat) :
    Ruler.frame (q.deck 0 w) (points (scan p) q (q.deck 0 w) n).head.nominal=
      q.deck (3*n) (w.drop n) := by
  induction n with
  | zero => rw [points,Ruler.origin,Nat.mul_zero,List.drop_zero]
  | succ n ih =>
    rw [crossed,literal _ _ _ ih]
    have z (b : Option Bool) : Reader.payload (scan p).table (3*n) b=0 := by
      simp [Reader.payload,scan]
    simp only [Reader.move,z,Nat.mul_zero,Nat.add_zero,Reader.stride_eq,Ruler.add,ih]
    rw [Nat.mul_succ,←List.tail_drop]
    exact next_deck ..

theorem marked (w : Word) (n : Nat) :
    seen (scan p) q (q.deck 0 w) n=w[n]? := by
  rw [literal _ _ _ (measured q p w n),List.head?_drop]

theorem counted (w : Word) (n : Nat) :
    count q (q.deck 0 w) p n=if w.length≤n then some w.length else none := by
  induction n with
  | zero =>
    rw [count,marked]
    cases w <;> rfl
  | succ n ih =>
    rw [count,ih,marked]
    by_cases a : w.length≤n
    · rw [if_pos a,if_pos (show w.length≤n+1 by omega)]
    rw [if_neg a]
    by_cases b : w.length≤n+1
    · rw [if_pos b,List.getElem?_eq_none b,show w.length=n+1 by omega]
      rfl
    rw [if_neg b,List.getElem?_eq_getElem (by omega)]
    rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
