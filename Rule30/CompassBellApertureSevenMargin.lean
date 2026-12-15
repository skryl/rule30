import Rule30.CompassBellApertureSevenAdjacent

namespace Rule30.Watched.Control.Seven.Edge
open FeedRail

structure Crossing (s : Row) (t q : Nat) : Prop where
  quiet : ∀ i<t, ¬alarm.fires (run s i)
  front : ∃ y,Onward y ∧ ∀ i : Int,i≤15*q+38 → run s t i=row (train q y) i

theorem transit {s : Row} {k : Nat} (h : Stable s)
    (e : journey k (capture s (38+7*k))=true) (n q : Nat) :
    Crossing (shift (15*(n+q)) s) (7*k+70*n) q := by
  let m := 38+7*k+70*n+15*q
  have a : Match (capture s m) (capture s (38+7*k)) (38+7*k) := by
    intro i l;rw [captured _ _ i (by unfold m;omega),captured _ _ i l]
  obtain ⟨z,u,g⟩ := journey_ok a e
  obtain ⟨y,v,p⟩ := u.carry n
  have b := transport q ((transport n g).trans p)
  rw [shiftTrain,shiftTrain,←shifts,←Nat.left_distrib] at b
  have r (i : Int) (l : i≤m) :
      shift (15*(n+q)) s i=shift (15*(n+q)) (row (capture s m)) i := by
    rw [shift,shift,row]
    by_cases t : i-↑(15*(n+q):Nat)≤0
    · rw [left _ _ t,h _ t]
    obtain ⟨j,w⟩ : ∃ j : Nat,i-↑(15*(n+q):Nat)=1+↑j :=
      ⟨(i-↑(15*(n+q):Nat)-1).toNat,by omega⟩
    rw [w,right,captured _ _ _ (by omega)]
  constructor
  · intro i l
    have w := b.silent i l
    rw [Watched.alarm_iff] at w ⊢
    rw [cone r _ 0 (by unfold m;omega),cone r _ 1 (by unfold m;omega)]
    exact w
  refine ⟨y,v,?_⟩
  intro i l
  rw [cone r _ i (by unfold m;omega),b.eq]

def readTime (n : Nat) := 5901+70*n

def launched (n : Nat) (a b : Bool) : Row :=
  if a then
    if b then shift (15*(n+47)) adjacent else dot (n+69)
  else if b then dot (n+70) else wall 0

theorem winner (n : Nat) : Crossing (launched n true false) (readTime n) 0 := by
  have u := transit (s:=dot 5) (k:=203)
    (by intro i h;rw [dot,flip,if_neg (by omega)]) single (n+64) 0
  rw [Nat.add_zero,←shiftDot,show n+64+5=n+69 by omega,
    show 7*203+70*(n+64)=readTime n by unfold readTime;omega] at u
  exact u

theorem runner (n : Nat) : Crossing (launched n false true) (readTime n) 1 := by
  have u := transit (s:=dot 5) (k:=203)
    (by intro i h;rw [dot,flip,if_neg (by omega)]) single (n+64) 1
  rw [←shiftDot,show n+64+1+5=n+70 by omega,
    show 7*203+70*(n+64)=readTime n by unfold readTime;omega] at u
  exact u

theorem doubleRun (n : Nat) : Crossing (launched n true true) (5880+70*n) 47 :=
  transit (s:=adjacent) (k:=840)
    (by intro i h;rw [adjacent,dot,flip,if_neg (by omega),flip,if_neg (by omega)])
    adjCheck n 47

end Rule30.Watched.Control.Seven.Edge
