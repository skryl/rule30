import Rule30.TrackSpoolSpindleWatchCause

/-!
The contact actually leaves four distinguishable words. The low
X carries the combined answer and the next four cells retain a
separate copy of the arrival. Thus both the waiting and the incoming
data can be recovered without looking at the earlier history.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread (Register)
open Ruler (frame)
open HiddenTile (Strip)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option Elab.async false

def pair (a b : Bool) := (if b then 0x800 else 0x600)+letter (a ^^ b)
def Pair (x : Row) (j : Int) (a b : Bool) := Strip x j 12 (pair a b)

theorem paired : ∀a b : Bool,∀u : Fin 1024,
    advance (fire a b u.val) 18%4096=pair a b := by
  decide +kernel

variable {x : Row} {j : Int} {a b : Bool} {k : Nat}

theorem combined (h : Strip x (j-34) 34 (armed a)) (r : Register x j b) :
    Pair (frame x 18) (j-34) a b := by
  have g : Strip x j 4 (Forward.state b) := fun i l => (r i l).symm
  obtain ⟨u,v⟩ := Burst.room g (by cases b <;> decide) 10
  have z := HiddenTile.Pace.join h v (clock a).2.2.1
  exact (steps z 18).trim (Nat.le_refl _) (paired a b u)

theorem Ready.pair (h : Ready x j a b k) :
    Pair (frame x (time (k+1))) (j-34) (turn a k) b := by
  rw [show time (k+1)=due k+18 by unfold due time;omega,Ruler.add]
  exact combined h.input h.pulse

theorem Pair.read (h : Pair x j a b) :
    X x j (a ^^ b) ∧ x (j+6)=(a ^^ b) ∧ x (j+11)=b ∧ (x (j+6) ^^ x (j+11))=a := by
  have l := h 6 (by decide)
  have r := h 11 (by decide)
  refine ⟨h.trim (by decide) (by cases a <;> cases b <;> rfl),?_⟩
  rw [show j+6=j+↑(6:Nat) by omega,show j+11=j+↑(11:Nat) by omega,l,r]
  cases a <;> cases b <;> decide

end Rule30.TrackSpool.Spindle.Watch
