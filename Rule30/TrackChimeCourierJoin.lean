import Rule30.TrackChimeCourierOverlap
import Rule30.TrackChimeTrioAlarm

/-! A one-orbit terminal handoff. The in-flight control gives way to
the recurring Trio controller. A physical phase-26 input initializes
the very first block, and later samples all come from the same row. -/
namespace Rule30.TrackChime.Courier.TrioStart
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 1500000

def program := (Bridge.compile (Trio.table (Trio.mode 26 1) (Trio.focus 26 1)
    (Trio.focus 26 2))).tape (Sequence.lay Beat.pad (Trio.control 26 2))
def west := Gate.target program
def epoch (k : Nat) := 73400320*k+1036004
def payload (x : Row) (k : Nat) := x (164+↑k)
def Launched (x : Row) (k : Nat) :=
  Port (source x 0 k) (prepare 391 k west) (payload x k)
def row (k : Nat) (b : Bool) (east : Row) :=
  view (initial (prepare 391 k west) b east) (-160-↑k)
def tail (x : Row) (k : Nat) := run x (epoch k)
def state (x : Row) (k : Nat) : Nat → Trio.State
  | 0 => Trio.latch (Beat.kind 26) 0 (payload x k)
  | m+1 => Trio.touch (Trio.mode 26 (2+m)) (Trio.focus 26 (2+m))
      (state x k m) (Trio.bit (tail x k) m)

variable {x : Row} {k : Nat}

theorem input (k : Nat) (b : Bool) (east : Row) :
    payload (row k b east) k=b := by
  rw [payload,row,view,show -160-(k:Int)+(164+↑k)=4 by omega]
  exact (window (startup _ _ _)).2.2.2.2

theorem ready (k : Nat) (b : Bool) (east : Row) : Launched (row k b east) k := by
  have h : source (row k b east) 0 k=initial (prepare 391 k west) b east := by
    funext j
    rw [source,run,row,view,view]
    congr 1;omega
  rw [Launched,h,input]
  exact startup ..

theorem raw (k : Nat) (east : Row) (j : Int) :
    row k false east j≠row k true east j ↔ j=164+↑k := by
  rw [row,row,view,view,only]
  omega

theorem first (g : Launched x k) :
    Ready (run x (73400320*k+482)) program (Gate.branch (payload x k)) := by
  have a := restored (x:=x) (t:=0) (k:=k) (y:=west) g
  rw [Nat.zero_add] at a
  have q := approach (y:=program) a
  have e : view (run (receive x (73400320*k)) 482) (-160)=run x (73400320*k+482) := by
    funext j
    rw [receive,HiddenTile.Fir.view_run,←run_add,view,view]
    congr 1;omega
  rwa [e] at q

theorem landed (g : Launched x k) :
    Ready (tail x k) (Trio.control 26 2) (Trio.encode (Trio.focus 26 2) (state x k 0)) := by
  have i (b : Bool) : Gate.branch b=Gate.result (Trio.encode (Trio.focus 26 1) 0) b :=
    by decide +revert +kernel
  have u := first g
  rw [i,program] at u
  have v := Sequence.send (Bridge.update _ u)
  rw [←run_add,←run_add,Trio.update,Beat.cost] at v
  have h : Trio.touch (Trio.mode 26 1) (Trio.focus 26 1) 0 (payload x k)=state x k 0 := by
    rw [state]
    cases payload x k <;> decide +kernel
  rw [h,Nat.add_assoc,show 482+(541678+493844)=1036004 by rfl] at v
  exact v

theorem visit (g : Launched x k) (m : Nat) :
    Ready (run (tail x k) (1048576*m)) (Trio.control 26 (2+m))
      (Trio.encode (Trio.focus 26 (2+m)) (state x k m)) := by
  induction m with
  | zero => rw [Nat.mul_zero,run,Nat.add_zero];exact landed g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,state]
    exact Trio.step (h:=Trio.mode 26 (2+m)) (r:=Trio.focus 26 (2+m))
      (q:=Trio.focus 26 (2+m+1)) (s:=state x k m)
      ⟨ih.base.trans (Trio.released 26 (2+m)),ih.word⟩

theorem loaded (g : Launched x k) (m : Nat) :
    Ready (run (tail x k) (1048576*m)) (Trio.tape 26 (2+m) (Trio.control 26 (2+m+1)))
      (Trio.encode (Trio.focus 26 (2+m)) (state x k m)) :=
  ⟨(visit g m).base.trans (Trio.released 26 _),(visit g m).word⟩

end Rule30.TrackChime.Courier.TrioStart
