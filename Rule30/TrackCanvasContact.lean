import Rule30.TrackCanvasLanding
import Rule30.TrackCanvasRun

/-!
Two adjacent contacts in the regular Y reader. An assignment here is
only a diagnostic. On the recurring run their value is always 11.
The same downstream gates act in all four tests.
-/
namespace Rule30.TrackCanvas.Contact
open TagRelay.Apex
open Rule30.HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open Rule30.Packet (Has)
open Routing.Op (LeftEq)

set_option Elab.async false
set_option maxHeartbeats 2500000

def scan := Bridge.script (writeY true)
def west (y : Row) := TagRelay.Sixteen.Switch.issue scan (Lift.supply y)
def press (x : Row) (a b : Bool) : Row := fun j =>
  if j=42489 then a else if j=42490 then b else x j
def change (x : Row) (a b : Bool) := press (run x 439801) a b

theorem gap : Bridge.gap scan=43639 := by
  rw [Bridge.gap,scan,Bridge.script,(TagRelay.Sixteen.Switch.geometry _).2]

variable {x y : Row}

theorem incoming (h : Ready x ((Bridge.compile (writeY true)).tape y) 3) :
    let z := view (run x 439801) 42489
    LeftEq z (Cross.supply (west y)) ∧ Has z 0 38 (Cross.message 3) := by
  have g : Ready x (Cross.issue (Bridge.gap scan) (west y)) 3 := h
  rw [gap] at g
  exact Cross.message_at (n:=43639) (y:=west y) (i:=3) g (by decide)

theorem received (h : Ready x ((Bridge.compile (writeY true)).tape y) 3) :
    run x 439801 42489=true ∧ run x 439801 42490=true :=
  ⟨((incoming h).2 0 (by decide)).symm,((incoming h).2 1 (by decide)).symm⟩

theorem only (h : Ready x ((Bridge.compile (writeY true)).tape y) 3)
    (a b : Bool) (j : Int) :
    change x a b j≠run x 439801 j ↔ (j=42489 ∧ a=false) ∨ (j=42490 ∧ b=false) := by
  by_cases g : j=42489
  · subst j
    simp [change,press,(received h).1]
  by_cases l : j=42490
  · subst j
    simp [change,press,(received h).2]
  simp [change,press,g,l]

theorem untouched (h : Ready x ((Bridge.compile (writeY true)).tape y) 3) :
    change x true true=run x 439801 := by
  funext j
  apply Classical.byContradiction
  intro k
  have z := (only h true true j).mp k
  simp at z

theorem routed (h : Ready x ((Bridge.compile (writeY true)).tape y) 3)
    (a b : Bool) : Ready (run (change x a b) 101877) y (Bank.phase (pending a b)) := by
  obtain ⟨g,m⟩ := incoming h
  have p : ∀j : Int,j≠0 → j≠1 →
      view (change x a b) 42489 j=view (run x 439801) 42489 j := by
    intro j l u
    rw [view,change,press,if_neg (by omega),if_neg (by omega),view]
  have q := Landing.landed g m p (a:=a) (b:=b) (by rfl) (by rfl)
  have e := TagRelay.Sixteen.Switch.action (Bridge.target (writeY true)) (y:=Lift.supply y) q
  have r := Lift.landed e
  have d : view (run (view (run (view (run (view (change x a b) 42489) 170) (-79))
      101264) (-42240)) 443) (-170)=run (change x a b) 101877 := by
    funext j
    rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,←run_add,←run_add]
    simp only [view]
    rw [HiddenTile.Fir.view_run,view]
    congr 1 <;> omega
  rw [d,Bridge.target,Bridge.before,Bridge.after] at r
  have t : writeY true (Landing.target a b)=Bank.phase (pending a b) := by
    cases a <;> cases b <;> rfl
  rwa [t] at r

end Rule30.TrackCanvas.Contact
