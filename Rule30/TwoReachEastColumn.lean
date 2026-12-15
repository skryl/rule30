import Rule30.TwoReachEastPayload
import Rule30.TwoReachFirstEdit

/-!
One arbitrary observation delay per physical command. Each command
appears, XOR a function of strictly earlier inputs, on its rightmost
ray at that delay. The map on infinite command streams is causally
invertible. Choosing delay 18*j+1 gives one fixed site at 57*j+1.
-/
namespace Rule30.Two.Reach.East.Column
open Feedback.Five
open Feedback.Five.Serial (Input)
open First.Dense (drop row)
open Recurrent (frame frame_zero frame_add translate)
open Archive (Match send erased)

def east (z : Row) (f : Input) : Nat → Row
  | 0 => z
  | j+1 => send (east z f j) (f j)

def bias (z : Row) (t : Nat) := run (erased z) t (-1+t)

/-- A stream of predetermined delays, even a nonmonotone one. -/
def observe (s : State) (lag : Nat → Nat) (f : Input) : Input := fun j =>
  run (row f s) (39*j+lag j) (-18*(j:Int)-1+lag j)

theorem tracked (s : State) (f : Input) (j : Nat) :
    Match (frame (row f s) (3*j)) (east (Archive.initial s) f j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,frame_zero,east]
    intro i l
    rw [row,if_neg (by omega),Archive.initial]
  | succ j ih =>
    have h := First.Dense.next (First.Dense.visit f s j).2
    rw [Nat.mul_succ,frame_add,east]
    have g := Archive.next ih h
    rwa [show drop f j 0=f j by simp [drop]] at g

theorem physical (s : State) (lag : Nat → Nat) (f : Input) (j : Nat) :
    observe s lag f j=(f j ^^ bias (east (Archive.initial s) f j) (lag j)) := by
  have a := Archive.head (tracked s f j) (lag j)
  rw [(First.Dense.visit f s j).1,Archive.bit] at a
  unfold frame at a
  rw [translate,← run_add,show 13*(3*j)=39*j by omega,
    show -1+↑(lag j)-6*↑(3*j:Nat)= -18*(j:Int)-1+lag j by omega] at a
  unfold observe bias
  exact (show ∀ p q r : Bool, (p ^^ q)=r → p=(r ^^ q) by decide) _ _ _ a

def calibration (z : Row) (lag : Nat → Nat) (out : Input) : Nat → Row
  | 0 => z
  | j+1 =>
    let u := calibration z lag out j
    send u (out j ^^ bias u (lag j))

def issue (s : State) (lag : Nat → Nat) (out : Input) : Input := fun j =>
  out j ^^ bias (calibration (Archive.initial s) lag out j) (lag j)

theorem calibrated (s : State) (lag : Nat → Nat) (out : Input) (j : Nat) :
    east (Archive.initial s) (issue s lag out) j=calibration (Archive.initial s) lag out j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [east,calibration,ih,issue]

theorem prescribe (s : State) (lag : Nat → Nat) (out : Input) :
    observe s lag (issue s lag out)=out := by
  funext j
  rw [physical,calibrated,issue]
  simp

theorem recover (s : State) (lag : Nat → Nat) (f : Input) :
    issue s lag (observe s lag f)=f := by
  have c (j : Nat) :
      calibration (Archive.initial s) lag (observe s lag f) j=east (Archive.initial s) f j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [calibration,east,ih,physical];simp
  funext j
  rw [issue,c,physical]
  simp

theorem before {f g : Input} {j : Nat} (e : ∀ i, i<j → f i=g i) (z : Row) :
    east z f j=east z g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [east,east,ih (fun i l => e i (by omega)),e j (by omega)]

theorem causal (s : State) (lag : Nat → Nat) {f g : Input} {j : Nat}
    (e : ∀ i, i<j → f i=g i) :
    observe s lag f j=observe s lag g j ↔ f j=g j := by
  rw [physical,physical,before e,Bool.xor_left_inj]

theorem online (s : State) (lag : Nat → Nat) {u v : Input} {j : Nat}
    (e : ∀ i, i≤j → u i=v i) :
    issue s lag u j=issue s lag v j := by
  have a : calibration (Archive.initial s) lag u j=calibration (Archive.initial s) lag v j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [calibration,calibration,ih (fun i l => e i (by omega)),e j (by omega)]
  rw [issue,issue,e j (by omega),a]

/-- One fixed site at a regular spacing. A nonnegative offset d
moves the read to site d, with delay d. -/
def straight (d j : Nat) := 18*j+1+d

theorem straight_raw (s : State) (f : Input) (d j : Nat) :
    observe s (straight d) f j=run (row f s) (57*j+1+d) d := by
  unfold observe straight
  rw [show 39*j+(18*j+1+d)=57*j+1+d by omega,
      show -18*(j:Int)-1+↑(18*j+1+d:Nat)=(d:Int) by omega]

theorem stationary (s : State) (out : Input) (d j : Nat) :
    run (row (issue s (straight d) out) s) (57*j+1+d) d=out j := by
  rw [← straight_raw,prescribe]

theorem fixed (s : State) (f : Input) (d : Nat) :
    issue s (straight d) (fun j => run (row f s) (57*j+1+d) d)=f := by
  rw [show (fun j => run (row f s) (57*j+1+d) d)=observe s (straight d) f
    by funext j;exact (straight_raw _ _ _ _).symm,recover]

end Rule30.Two.Reach.East.Column
