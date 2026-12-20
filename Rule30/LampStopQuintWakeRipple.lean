import Rule30.LampStopQuintWakeRippleTape
import Rule30.LampStopQuintWakeMeetGuard

/-!
Arbitrary-length ripple addition, all on a single ordinary orbit.
The operand tape is independent of the initial register and of
the entire field east of its boundary. There is one live raw sum
per digit and the last carry is in the original pair format.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def time : List Digit → Nat
  | [] => 0
  | p::w => ticks p + time w

def distance (w : List Digit) := 780*w.length

def carry (c : Bool) : List Digit → Bool
  | [] => c
  | p::w => carry (nextBit c p) w

def load (x : Row) (w : List Digit) := slide (-420) (machine (slide 420 x) w)

variable {x : Row} {c : Bool}

theorem clock (w : List Digit) : time w % 12=0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [time,ticks]
    split <;> omega

theorem west (x : Row) (w : List Digit) (i : Int) (a : i< -1675) :
    load x w i=tape w (i+420) := by
  rw [load,slide,machine,if_pos (by omega),show i- -420=i+420 by omega]

theorem east (x : Row) (w : List Digit) (i : Int) (a : -1675≤i) :
    load x w i=x i := by
  rw [load,slide,machine,if_neg (by omega),slide,show i- -420-420=i by omega]

private theorem done (h : Pair x 420 true c) (w : List Digit) :
    Pair (run (machine x w) (time w)) (420-↑(distance w)) true (carry c w) := by
  induction w generalizing x c with
  | nil =>
    have e : machine x []=x := by
      funext i
      rw [machine,tape]
      split
      · exact (commonWest h _ (by omega)).symm
      rfl
    rw [e]
    exact h
  | cons p w ih =>
    rw [time,run_add,resume h,moved,carry,
      show (420-↑(distance (p::w)):Int)=420-↑(distance w)+ -780 by
        simp only [distance,List.length_cons];omega]
    exact movedPair (-780) (ih (ready h p))

theorem finish (h : Pair x 0 true c) (w : List Digit) :
    Pair (run (load x w) (time w)) (-↑(distance w)) true (carry c w) := by
  rw [load,moved,show -(↑(distance w):Int)=420-↑(distance w)+ -420 by omega]
  exact movedPair (-420) (done (movedPair 420 h) w)

private theorem emitted (h : Pair x 420 true c) (u : List Digit) (p : Digit) (w : List Digit) :
    run (machine x (u++p::w)) (time u+1352) (40-↑(distance u))=sum (carry c u) p := by
  induction u generalizing x c with
  | nil => exact output h p w
  | cons q u ih =>
    rw [List.cons_append,time,Nat.add_assoc,run_add,resume h,moved,slide,carry,
      show 40-↑(distance (q::u))- -780=40-↑(distance u) by
        simp only [distance,List.length_cons];omega]
    exact ih (ready h q)

theorem read (h : Pair x 0 true c) (u : List Digit) (p : Digit) (w : List Digit) :
    run (load x (u++p::w)) (time u+1352) (-380-↑(distance u))=sum (carry c u) p := by
  rw [load,moved,slide,show -380-↑(distance u)- -420=40-↑(distance u) by omega]
  exact emitted (movedPair 420 h) u p w

/-- A linear bound on the finite preparation in the western stock. -/
theorem exterior (h : Pair x 0 true c) (w : List Digit) (i : Int)
    (a : i≤ -↑(distance w)-60*↑(time w+1:Nat)) : load x w i=stock 0 i := by
  let m := time w+1
  have g := Meet.Filter.transport (finish h w) (clock w) (m:=m) (by unfold m;omega)
  have q := g.common (j:=i+↑(distance w)+60*↑m) (by unfold m;omega)
  rw [Meet.Filter.translated,show -(↑(distance w):Int)-60*↑m+(i+↑(distance w)+60*↑m)=i by omega] at q
  rw [q,stock,stock]
  congr 1
  unfold distance
  omega

end Rule30.LampStop.Quint.Wake.Ripple
