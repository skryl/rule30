import Rule30.ForwardLoomBraidBell110EastDeck

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

/-- All three sites occur on the original orbit. -/
def probe (x : Row) (k : Nat) := read (face (run x (period*k)))
def Silent (x : Row) (k : Nat) := ∀j,j<k → probe x j=false
def Fires (x : Row) (k : Nat) := Silent x k ∧ probe x k=true

variable {x : Row} {k : Nat}

theorem physical (x : Row) (k : Nat) :
    probe x k=if run x (period*k+10055) 9 then run x (period*k+10055) 8
      else run x (period*k+10055) 10 := by
  rw [probe,readAt,←run_add]

theorem Live.waiting (h : Live x true) (q : Silent x k) :
    Live (run x (period*k)) true := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    have g := (ih (fun j l => q j (by omega))).next
    rw [←run_add,←Nat.mul_succ] at g
    have m := q k (by omega)
    rw [probe] at m
    simpa only [m,Bool.not_false] using g

theorem Live.hit (h : Live x true) (q : Fires x k) :
    Live (run x (period*(k+1))) false := by
  have g := (h.waiting q.1).next
  have m := q.2
  rw [probe] at m
  rw [←run_add,←Nat.mul_succ,m] at g
  exact g

theorem Live.dispatch (h : Live x true) (q : Silent x k) :
    Has (run x (period*k+10062)) 0 8 (gate (probe x k)) := by
  rw [run_add]
  exact (h.waiting q).round.gate.2

theorem Live.fresh (h : Live x true) (q : Silent x k) :
    Has (run x (period*k+10055)) (-7) 13 1855 ∧
    Has (run x (period*k+10055)) 6 2 2 := by
  have a := (h.waiting q).round.front
  have r := (readied safe (y:=Bell110.send.load deck) a.1).1
  rw [run_add]
  constructor
  · intro i l
    have w := r i l
    change (1855:Nat).testBit i=run (run x (period*k)) 10055 (6+(-13+↑i)) at w
    rwa [show (6:Int)+(-13+↑i)= -7+↑i by omega] at w
  intro i l
  have w := a.2 i l
  change (2:Nat).testBit i=run (run x (period*k)) 10055 (6+(0+↑i)) at w
  simpa using w

end Rule30.ForwardLoom.Braid.Bell110Dock.East
