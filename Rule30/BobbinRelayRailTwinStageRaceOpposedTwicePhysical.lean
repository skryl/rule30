import Rule30.BobbinRelayRailTwinStageRaceOpposedTwiceAfter

/-!
Direct physical coordinates. The diagnostic changes only the
early enable bit at tick 2 and the late pair at tick 557. The
natural output and all its recurring copies are ordinary Rule 30.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def set (x : Row) (p : Int) (b : Bool) : Row := fun i => if i=p then b else x i
def setting (x : Row) (c : Bool) := set (set x 5649 c) 5648 c

def diagnostic (x : Row) (b c : Bool) (r : Nat) : Bool :=
  let y := Rec.trial x 2 2 b
  if tick r<557 then Rule30.run y (tick r-2) (site r)
  else Rule30.run (setting (Rule30.run y 555) c) (tick r-557) (site r)

theorem evolve (x : Tape) (n t : Nat) :
    Rule30.run (shift (row x) n) t=shift (row (steps x t)) (n+t) := by
  funext i
  rw [shifted,shift,←run_eq,RingScan.saved,show i-↑(n+t)+↑t=i-↑n by omega]

theorem pin (x : Tape) (n i : Nat) (b : Bool) :
    set (shift (row x) n) (↑n-↑i) b=shift (row (replace x i b)) n := by
  funext p
  rw [set,shift,shift,RingScan.row,RingScan.row]
  by_cases h : p=↑n-↑i
  · rw [if_pos h,if_neg (by omega),replace,if_pos (by omega)]
  rw [if_neg h]
  split
  · rfl
  rw [replace,if_neg (by omega)]

theorem earlyRow (x : Tape) (n : Nat) (b : Bool) :
    Rec.trial (start x n) 2 2 b=shift (row (enabled x n b)) (far n+2) := by
  change set (Rule30.run (start x n) 2) 2 b=_
  rw [start,evolve,show (2:Int)=↑(far n+2)-↑(far n) by omega,pin]
  rfl

theorem lateRow (x : Tape) (n : Nat) (b c : Bool) :
    setting (Rule30.run (Rec.trial (start x n) 2 2 b) 555) c=
      shift (row (edited x n b c)) (far n+557) := by
  rw [earlyRow,evolve,setting,show far n+2+555=far n+557 by omega,
    show (5649:Int)=↑(far n+557)-↑n by unfold far;omega,
    show (5648:Int)=↑(far n+557)-↑(n+1) by unfold far;omega,pin,pin]
  rfl

theorem physical (x : Tape) (n t i : Nat) :
    Rule30.run (shift (row x) n) t (↑t+↑n-↑i)=steps x t i := by
  rw [evolve,shift,RingScan.row,if_neg (by omega),
    show (-((↑t:Int)+↑n-↑i-↑(n+t))).toNat=i by omega]

theorem trialView (x : Tape) (n : Nat) (b c : Bool) (r : Nat) :
    diagnostic (start x n) b c r=view x n b c r := by
  unfold diagnostic view
  dsimp only
  split
  · rw [earlyRow,show site r=↑(tick r-2:Nat)+↑(far n+2)-↑(far n+267) by unfold site tick;omega,
      physical]
  rw [lateRow,show site r=↑(tick r-557:Nat)+↑(far n+557)-↑(far n+267) by
    unfold site tick at *;omega,physical]

variable {x : Tape} {n i j r k : Nat} {a : Bool}

theorem trial (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (b c : Bool) (l : r≤choose i b c) :
    diagnostic (start x n) b c r=(r != choose i b c) :=
  (trialView _ _ _ _ _).trans (causal hn p h d b c l)

theorem natural (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (l : r≤output i j) :
    Rule30.run (start x n) (tick r) (site r)=(r != output i j) := by
  have q := forward_sample (n:=far n+267) (AndWave.exactFront (selected hn p h d).1) l
  rw [run_eq,←steps_add] at q
  rw [start,show site r=↑(tick r)+↑(far n)-↑(far n+267) by unfold site tick;omega,physical]
  exact q

theorem repeatRead (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (l : k≤output i j) (r : Nat) :
    Rule30.run (start x n) (tick k+180*r) (site k-88*↑r)=(k != output i j) := by
  obtain ⟨u,w⟩ := selected hn p h d
  have v := AndWave.exactFront (Bridge.refresh (by omega) u w r).1
  rw [show far n+268+268*r=far n+267+268*r+1 by omega] at v
  have q := forward_sample v l
  rw [run_eq,←steps_add,←steps_add,show 182+(180*r+15*k)=tick k+180*r by unfold tick;omega] at q
  rw [start,show site k-88*↑r=↑(tick k+180*r)+↑(far n)-↑(far n+267+268*r) by
    unfold site tick;omega,physical]
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
