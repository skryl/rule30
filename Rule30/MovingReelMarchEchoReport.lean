import Rule30.MovingReelMarchEchoFlip

/-!
At tick 1482 of any round the two generated archives agree through
offset 136. Toggling offset 137 reverses every later tail reading.
The unedited recurrence is independent of this diagnostic.
-/
namespace Rule30.MovingReel.March.Echo
open ForwardLoom.Braid (view view_run)

structure Changed (z : Row) (b : Bool) : Prop where
  west : West z rail
  input : Has z (fresh b)

variable {z : Row} {b : Bool}

theorem Changed.first (h : Changed z b) (j : Nat) (l : j<11) : Reading z b j := by
  have w : West z (route beginPart (route endPart (probe rail))) := by
    have e : West z (route commands (probe rail)) := fun j l=>(h.west j l).trans (fixed j l)
    rw [commands,route,List.foldr_append] at e
    exact e
  have g := sound (changedOK b) w h.input
  have a := history (changedOK b) w h.input
  have u := history (endOK b) g.1 g.2
  rw [show beginPart.length=(diagnosticLog b).length by cases b <;> decide +kernel] at u
  exact (a.join u).reading (changedReads b j l)

theorem Changed.recovered (h : Changed z b) : Ready (view (run z 1573) (-673)) true b := by
  have w : West z (route commands (probe rail)) := fun j l=>(h.west j l).trans (fixed j l)
  have g := changedStored b w h.input
  rw [count] at g
  have e := receive g.1 g.2
  rw [show view (run (station z 57) 91) 68=view (run z 1573) (-673) by
    funext j
    rw [station,view_run,view,view,view,←run_add,
      show 26*57+91=1573 by decide,
      show position 57+(68+j)= -673+j by unfold position;omega]] at e
  exact ⟨e.1,e.2⟩

theorem nextFrame (z : Row) (n : Nat) :
    frame z (n+1)=view (run (frame z n) 1573) (-673) := by
  funext j
  rw [frame,frame,view_run,view,view,view,Nat.mul_succ,run_add]
  congr 1;omega

theorem Changed.later (h : Changed z b) (n : Nat) : Ready (frame z (n+1)) true b := by
  induction n with
  | zero => exact h.recovered
  | succ n ih => rw [nextFrame];exact ih.next

def report (z : Row) (n : Nat) := run z (1573*n+104) (-673*(n:Int)-40)

theorem reportOf {n : Nat} (h : Reading (frame z n) b 0) : report z n=b := by
  have a := h.2.2
  rw [Fifo.lane,frame,view_run,view,←run_add,show 26*(Fifo.slot 0+2)=104 by decide,
    show -673*(n:Int)+(position (Fifo.slot 0+2)+12)= -673*n-40 by
      unfold position Fifo.slot;omega] at a
  exact a

theorem repeated (b : Bool) (n : Nat) : report (start b) n=b :=
  reportOf (readings (recur b n) 0 (by decide))

theorem Changed.permanent (h : Changed z b) (n : Nat) : report z n=b := by
  apply reportOf
  cases n with
  | zero =>
    rw [show frame z 0=z by funext j;simp [frame,view,run]]
    exact h.first 0 (by decide)
  | succ n => exact readings (h.later n) 0 (by decide)

def edit (b : Bool) (n : Nat) : Row := fun j=>
  let bit := run (start b) (1573*n+1482) j
  if j= -673*(n:Int)-604 then !bit else bit

theorem altered (b : Bool) (n : Nat) :
    nextEdited (frame (start b) n)=view (run (edit b n) 91) (-673*(n:Int)-673) := by
  have e : flip (station (frame (start b) n) 57)=view (edit b n) (-673*(n:Int)-741) := by
    funext j
    simp only [flip,station,frame,view_run,view,←run_add,edit,
      show 26*57=1482 by decide,show position 57= -741 by decide,
      show -673*(n:Int)-741+j= -673*n-604 ↔ j=137 by omega,
      show -673*(n:Int)+(-741+j)= -673*n-741+j by omega]
  funext j
  rw [nextEdited,e,view_run,view,view,view]
  congr 1;omega

theorem diagnostic (b : Bool) (n k : Nat) :
    run (start b) (1573*(n+1+k)+104) (-673*(↑(n+1+k:Nat):Int)-40)=b ∧
    run (edit b n) (91+(1573*k+104)) (-673*(↑(n+1+k:Nat):Int)-40)=(!b) := by
  have e := (recur b n).trigger
  have g := (Changed.mk e.1 e.2).permanent k
  rw [report,altered,view_run,view,←run_add,
    show -673*(n:Int)-673+(-673*k-40)= -673*↑(n+1+k:Nat)-40 by omega] at g
  exact ⟨repeated b _,g⟩

end Rule30.MovingReel.March.Echo
