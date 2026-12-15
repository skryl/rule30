import Rule30.ForwardLoomPocketSimulation

/-! A diagnostic intervention is separate from the unedited
simulation. Both outcomes are insensitive to everything strictly
east of the moving contact once the key opens. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide hiding walk
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4000
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert
variable (a b : Bool) {y : Row}

def boundary := run (board a b) (duration a)
def change := invert (boundary a b) (pin a)
def display (z : Row) (i : Nat) := Gate.patched (board a b) z (duration a) i 2

theorem key : Key.Open (boundary a b) (Window.index (duration a)) true := by
  rw [boundary,board,layout]
  exact Near.gateShift (Near.activate _ (opening a b))

theorem suffix (g : ∀j<pin a,y j=boundary a b j) :
    Window.Rhythm y (y (pin a)) (duration a) (Window.lag (duration a)+1) := by
  have o := Key.preserved (y:=y) (key a b) (by
    intro j l
    apply g
    rw [←whereAt];exact l)
  have h := Near.unrestricted (x:=y) (Nat.zero_le (duration a)) (by rw [run];exact o)
  rw [run,Nat.sub_zero,Nat.zero_add,whereAt] at h
  exact h

theorem future : duration a+Window.lag (duration a)+1=date a := (whenAt a)

theorem early (i : Nat) (l : i<duration a) :
    display a b y i=pulse i := by
  rw [display,Gate.patched,if_pos l,(report a b).2.prior i
    (by have := future a;omega),Column.Heartbeat.pattern]
  simp


theorem intact (g : ∀j<pin a,y j=boundary a b j) (h : y (pin a)=false) (i : Nat) :
    display a b y i=pulse i := by
  by_cases l : i<duration a
  · exact early a b i l
  rw [display,Gate.patched,if_neg l,(suffix a b g).quiet h,Column.Heartbeat.pattern,
    Nat.add_sub_of_le (by omega)]
  simp

theorem trigger (g : ∀j<pin a,y j=boundary a b j) (h : y (pin a)=true) :
    (∀i<date a,display a b y i=pulse i) ∧
    pulse (date a)=true ∧ display a b y (date a)=false := by
  have e := future a
  have v := suffix a b g
  constructor
  · intro i l
    by_cases u : i<duration a
    · exact early a b i u
    rw [display,Gate.patched,if_neg u,v.prior _ (by omega),Column.Heartbeat.pattern,
      Nat.add_sub_of_le (by omega)]
    simp
  have z := v.active h
  rw [Column.Heartbeat.pattern,Nat.mul_zero,Nat.add_zero,←Nat.add_assoc,e] at z
  rw [display,Gate.patched,if_neg (by omega),show date a-duration a=
    Window.lag (duration a)+1 by omega]
  exact z


theorem uniqueChange (i : Int) :
    change a b i≠boundary a b i ↔ i=pin a := by
  rw [change,invert];split <;> simp_all

theorem newBit : change a b (pin a)=b := by
  rw [change,invert,if_pos rfl,boundary,release,Bool.not_not]

theorem veto (i : Nat) : display a false (change a false) i=pulse i :=
  intact a false (fun _ l => by rw [change,invert,if_neg (by omega)]) (newBit a false) i

theorem force :
    (∀i<date a,display a true (change a true) i=pulse i) ∧
    pulse (date a)=true ∧ display a true (change a true) (date a)=false :=
  trigger a true (fun _ l => by rw [change,invert,if_neg (by omega)]) (newBit a true)

end Rule30.ForwardLoom.Spark.Pocket
