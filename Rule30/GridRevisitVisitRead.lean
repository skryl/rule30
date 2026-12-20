import Rule30.GridRevisitVisitClock

/-!
The physical suffix determines arbitrarily many binary digits of the second value while the first count still runs. An underflow changes the low latch. Its entire post-underflow suffix still determines the same unbounded value.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

abbrev closing := (under.take 12).reverse

def view (q : Phase4) (b : Bool) (w : Trace) : Transform :=
  fun y => fillTrace w (mix q b y)

def decode (q : Phase4) (b : Bool) (w : Trace) :=
  (clock q b).decode (view q b w)

variable {x : Tape} {n i j a : Nat} {q : Phase4} {b : Bool}

theorem lens (q : Phase4) (b : Bool) (w : Trace) :
    Unitriangular (view q b w) := (linear q b).comp (law w)

theorem sample (q : Phase4) (b : Bool) (w : Trace) (a d : Nat) :
    (clock q b).sample (view q b w) a d =
      fillTrace w (side q b a) ((clock q b).tap d) := by
  change fillTrace w (mix q b (Arithmetic.iterate (lap q b) a Odometer.blank)) _=_
  rw [laps,undo]

theorem read (q : Phase4) (b : Bool) (w : Trace) (a d : Nat) :
    decode q b w (fillTrace w (side q b a)) d=a%2^d :=
  (clock q b).read (lens _ _ _) _ _ _ fun _ _ => (sample _ _ _ _ _).symm

theorem bound (q : Phase4) (b : Bool) (d : Nat) :
    (clock q b).tap d≤5+24*2^d := (clock q b).bounded d

theorem flip (q : Phase4) (b : Bool) (w : Trace) (a d : Nat) :
    let t := (clock q b).tap d
    fillTrace w (side q b (a+2^d)) t=(!fillTrace w (side q b a) t) := by
  dsimp only
  rw [←sample,←sample]
  exact (clock q b).flip (lens _ _ _) a d

theorem Both.read (h : Both x n i q b a) (d : Nat) :
    decode q b [] (drop x n) d=a%2^d := by
  rw [h.2]
  exact Visit.read q b [] a d

theorem Both.exitState (h : Both x n 0 q b a) :
    drop (steps x 12) n=fillTrace closing (side q b a) := by
  have f : Future x n under := h.1.mark.future
  have u := Live.split (x:=x) (n:=n) (u:=closing) (a:=under.drop 12)
    (by rw [List.reverse_reverse,List.take_append_drop];exact f)
  have e : trace (steps x 12) n 12=closing := u.1
  rw [Repeat.before,e,h.2]

theorem Both.after (h : Both x n 0 q b a) (d : Nat) :
    decode q b closing (drop (steps x 12) n) d=a%2^d := by
  rw [h.exitState]
  exact Visit.read q b closing a d

end Rule30.Grid.Revisit.Visit
