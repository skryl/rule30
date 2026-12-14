import Rule30.CompassDistance

/-!
The old position determines an input to an ordinary three-site Rule 30
gate. Its output programs the returning signal. The same continuation
works with either possible distance, independent of the trailing wake.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Trip
open Motion (Tape)
open Schedule (atTime)
open FiniteDriver (Machine)
open Ruler

theorem later (x : Row) (t r s : Nat) (j : Int) :
    run (atTime x t r) s j=run x (t+s) (↑t-r+j) := by
  have e : atTime x t r=shift (run x t) (↑t-r) := by
    funext i
    rw [Schedule.site,shift,Int.add_comm i]
  rw [e,Wake.displaced,←run_add]
  congr 1
  omega

def stem (n : Nat) (w : Tape) := toMark n (extend 2 (ask true 0 w))
def stemCode (n : Nat) := (toMarkCode n).comp ((extendCode 2).comp (Driver.askCode true 0))

theorem stem_ok (n : Nat) (w : Tape) : (stemCode n).run w=stem n w := by
  rw [stemCode,Machine.combine,Machine.combine,toMark_ok,extend_ok,Driver.ask_ok,stem]

def compareAt (n : Nat) := 2571+1050*n
def cost (n : Nat) := 3132+945*n
def gate (n : Nat) := 3241+1050*n
def site (n : Nat) : Int := 109+105*n
def handoff (n : Nat) := 4080+1050*n
def input (n : Nat) := 4120+945*n

variable {x : Row} {w : Tape} {c n : Nat}

theorem mounted (h : Ready c (stem n w) x) :
    Ready (Lift.store c+2) (ask true 0 w) (atTime x (compareAt n) (cost n)) := by
  have r := grow (n:=2) (shrink (n:=n) h)
  rw [←Schedule.join,ahead,if_neg (by unfold Lift.store;split <;> decide),
    show stop n+820*2=compareAt n by unfold stop compareAt;omega,
    show width n+940*2=cost n by unfold width cost;omega] at r
  exact r

private theorem active (c : Nat) : 9*0+3≤Lift.store c+2 := by
  unfold Lift.store
  split <;> omega

private theorem value (c : Nat) :
    high 0 (Lift.store c+2)=decide (c=0) ∧ answer true 0 (Lift.store c+2)=Relay.positive c := by
  by_cases e : c=0 <;> simp [high,answer,Lift.store,e,Relay.positive] <;> decide

theorem receipt (h : Ready c (stem n w) x) :
    run x (gate n) (site n-1)=true ∧ run x (gate n) (site n)=false ∧
    run x (gate n) (site n+1)=decide (c=0) ∧
    run x (gate n+1) (site n)=Relay.positive c := by
  have e := (mounted h).inputs (active c)
  dsimp only at e
  rw [later,later,later,later,(value c).1,(value c).2,←Nat.add_assoc,
    show compareAt n+delay 0=gate n by change compareAt n+670=gate n;unfold compareAt gate;omega,
    show ↑(compareAt n)-(cost n:Int)+(↑(delay 0)-1)=site n-1 by
      change ↑(compareAt n)-(cost n:Int)+(670-1)=site n-1;unfold site compareAt cost;omega,
    show ↑(compareAt n)-(cost n:Int)+↑(delay 0)=site n by
      change ↑(compareAt n)-(cost n:Int)+670=site n;unfold site compareAt cost;omega,
    show ↑(compareAt n)-(cost n:Int)+(↑(delay 0)+1)=site n+1 by
      change ↑(compareAt n)-(cost n:Int)+(670+1)=site n+1;unfold site compareAt cost;omega] at e
  exact e

theorem readBack (h : Ready c (stem n w) x) :
    Ready (Relay.positive c).toNat w (atTime x (handoff n) (input n)) := by
  have a := Schedule.one (o:=.query true 0) (mounted h) (active c)
  change Ready (answer true 0 (Lift.store c+2)).toNat w
    (atTime (atTime x (compareAt n) (cost n)) 1509 988) at a
  rw [(value c).2,←Schedule.join,
    show compareAt n+1509=handoff n by unfold compareAt handoff;omega,
    show cost n+988=input n by unfold cost input;omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Port.Trip
