import Rule30.TrackSpoolSpindleWatchFourForever

/-!
Two raw register sites alternate as control and target. U toggles
the west pin C if X is high. V toggles the east pin X if C is high.
Each plate restores the full four-state aperture, with no loss of
information. The interior intervention checks use two further ticks.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Latch
open Ruler (frame)
open StripPlan (Part)
open HiddenTile (Strip)
open HiddenTile.Cascade (change)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option Elab.async false

def key (x c : Bool) := state x (x ^^ c)
def gate (v : Bool) : Part := if v then ⟨20,11,0xf4abe,by decide,by decide⟩ else chip 0
def first (v x c : Bool) := if v then x ^^ c else x
def second (v x c : Bool) := if v then c else c ^^ x
def hot (v x c : Bool) := if v then x else c
def pin (v x c : Bool) := if v then c else x ^^ c
def altX (v x : Bool) := if v then x else !x
def altC (v c : Bool) := if v then !c else c
def block (v x c : Bool) (u : Nat) :=
  2^(gate v).width*(4096*u+word (key x c))+(gate v).code
def probe (v x c : Bool) (u : Nat) :=
  advance (block v x c u) ((gate v).ticks-2)%65536

theorem checked : ∀v x c : Bool,∀u : Fin 32,
    (probe v x c u.val).testBit 12=pin v x c ∧
    advance (probe v x c u.val) 2%4096=word (key (first v x c) (second v x c)) ∧
    (hot v x c=true →
      change (probe v x c u.val) 12 (!pin v x c)=probe v (altX v x) (altC v c) u.val) := by
  decide +kernel

variable {z : Row} {j : Int} {v x c : Bool}

theorem read (h : Port z j (key x c)) : z (j+11)=x ∧ z (j+8)=c := by
  obtain ⟨a,_,_,b⟩ := h.raw
  rw [a,b]
  cases x <;> cases c <;> decide

theorem ready (h : Port z j (key x c)) (s : StripPlan.Ready z j [gate v]) :
    ∃u : Fin 32, Strip (frame z ((gate v).ticks-2)) (j-↑(gate v).width) 16 (probe v x c u.val) := by
  obtain ⟨u,y⟩ := Burst.room h (readout _).1 5
  have g := HiddenTile.Pace.join s.first y (gate v).bound
  exact ⟨u,(steps g ((gate v).ticks-2)).trim (by cases v <;> decide) rfl⟩

theorem forward (h : Port z j (key x c)) (s : StripPlan.Ready z j [gate v]) :
    Port (frame z (gate v).ticks) (j-↑(gate v).width) (key (first v x c) (second v x c)) := by
  obtain ⟨u,g⟩ := ready h s
  have a := steps g 2
  rw [←Ruler.add,Nat.sub_add_cancel (by cases v <;> decide)] at a
  exact a.trim (Nat.le_refl _) (checked v x c u).2.1

theorem clear (h : Port z j (key x c)) (v : Bool) : StripPlan.Clear z j (gate v) := by
  intro i l
  have g : 2*(gate v).ticks≤(gate v).width+8 := by cases v <;> decide
  exact h.clear i (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four.Latch
