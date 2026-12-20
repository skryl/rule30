import Rule30.TrackSpoolSpindleThreadMount

/-!
Causal control by a generated Reel Z operand. The only diagnostic
change is a single cell in the Z byte. The data slots, packet timings,
every later command and the downstream stock are identical.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Rule30.Forward (Op)
open StripPlan (Part)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

def due (i : Nat) := 60+312*(i+1)
def History (x : Row) (j : Int) (b : Bool) (w : Nat → Op) (n : Nat) (ps : List Part) :=
  (∀i,i≤n → Register (frame x (due i)) (cut j i) (folded b w i)) ∧
  X (frame x (time n)) (endAt j n) (folded b w n) ∧
  StripPlan.Ready (frame x (time n)) (endAt j n) ps
def Changed (x : Row) (j : Int) (b : Bool) (w : Nat → Op) (n : Nat) (ps : List Part) :=
  (∀i,i≤n → Register (frame x (due i-41)) (cut j i) (folded b w i)) ∧
  X (frame x (time n-41)) (endAt j n) (folded b w n) ∧
  StripPlan.Ready (frame x (time n-41)) (endAt j n) ps

variable {x : Row} {j : Int} {w : Nat → Op} {b : Bool} {n : Nat} {ps : List Part}

theorem Mounted.run (h : Mounted x j b w n ps) : History x j b w n ps := by
  obtain ⟨g,v,p⟩ := h.execute h.openGate.original (fun _ _ => rfl)
  constructor
  · intro i l
    rw [due,Ruler.add];exact g i l
  rw [time,Nat.add_assoc,Ruler.add]
  exact ⟨v,p⟩

theorem Mounted.edited (h : Mounted x j b w n ps) (d : Bool) :
    Changed (edit x j d) j d w n ps := by
  have f : ∀r,r<j → frame (edit x j d) 19 r=frame x 60 r := by
    intro r l
    rw [show frame x 60=frame (frame x 41) 19 from Ruler.add x 41 19]
    apply light_cone
    intro i _ a
    rw [edit,Forward.put,if_neg (by omega)]
  obtain ⟨g,v,p⟩ := h.execute (h.openGate.switched d) f
  constructor
  · intro i l
    rw [show due i-41=19+312*(i+1) by unfold due;omega,Ruler.add]
    exact g i l
  rw [show time n-41=19+(312*(n+2)+8) by unfold time;omega,Ruler.add]
  exact ⟨v,p⟩

theorem Mounted.cause (h : Mounted x j b w n ps) (d : Bool) :
    Burst.Ytape x (j+549) 1=Burst.capture [true] b ∧
    Burst.Ztape x (j+549) 1=Burst.result [true] b ∧
    frame x 41 (j+489)=b ∧ edit x j d (j+489)=d ∧
    (∀i,i≠j+489 → edit x j d i=frame x 41 i) ∧
    History x j b w n ps ∧ Changed (edit x j d) j d w n ps :=
  ⟨h.openGate.read.1,h.openGate.read.2,h.openGate.marker,
    by rw [edit,Forward.put,if_pos rfl],fun i l => by rw [edit,Forward.put,if_neg l],
    h.run,h.edited d⟩

end Rule30.TrackSpool.Spindle.Thread
