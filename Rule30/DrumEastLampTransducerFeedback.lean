import Rule30.DrumEastLampTransducerFinite

/-! Generated states are reused. On an ordinary orbit the two raw
sites observed now determine the operands of the next transition.
A separate diagnostic changes only the last write port. The same
unread program then runs from that altered state at all later times. -/
namespace Rule30.DrumEast.Lamp.Branch
open Recurrent (frame frame_add frame_zero translate)
open DrumMirror.Rail (Held)
open Roll (atSame)
open Stream.Reader (view)
open EdgeTrain (put)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

def writeTick (j : Nat) := 190632+188760*j
def changed (x : Row) (j : Nat) (v : Bool) :=
  put (run x (writeTick j)) (Stream.Reader.path (writeTick j)+517) v

def restart (x : Row) (j : Nat) (v : Bool) :=
  frame (put (view x (writeTick j)) 517 v) 81

def later (y : Row) (k : Nat) : Row :=
  fun i => run (frame y (660*(22*k+21)+329)) 45 (i-20)

def tailProgram (p : Program) (j : Nat) : Program := fun i => p (j+i)
def remaining {α : Type} (f : Nat → α) (j : Nat) := fun k => f (j+k)

theorem continueAt {p : Program} {j : Nat} {x : Row} {a b : Bool}
    (h : ∀n,Held x (tape p j n) 690 (wide a b)) (i n : Nat) :
    let q := state (tailProgram p j) a b i
    Held (frame x (660*i)) (tape p (j+i) n) 690 (wide q.1 q.2) := by
  induction i generalizing n with
  | zero =>
    rw [Nat.mul_zero,frame_zero]
    exact h n
  | succ i ih =>
    have t := ih (n+1)
    dsimp only at t ⊢
    rw [tape,issued] at t
    rw [state,step,tailProgram,Nat.mul_succ,frame_add,← Nat.add_assoc]
    exact (execute t).2.2

theorem shiftedProgram (fs : Tables) (s : Nat → Bool) (j : Nat) :
    tailProgram (program fs s) (22*j)=program (remaining fs j) (remaining s j) := by
  funext i
  simp only [tailProgram,program,remaining]
  rw [show (22*j+i)/22=j+i/22 by omega,show (22*j+i)%22=i%22 by omega]

theorem continueRead {p : Program} {j : Nat} {x : Row} {a b : Bool}
    (h : ∀n,Held x (tape p j n) 690 (wide a b)) (k : Nat)
    (m : (p (j+(22*k+21))).1=6) :
    observes (later x k)=true ∧
      (later x k 76,later x k 81)=state (tailProgram p j) a b (22*(k+1)) := by
  have t := continueAt h (22*k+21) 1
  dsimp only at t
  rw [tape,issued,script,m,if_pos (by decide)] at t
  obtain ⟨u,v,w⟩ := image (preamble t)
  rw [← frame_add] at u v w
  constructor
  · apply (observed _).mpr
    intro i l
    rw [u i l,later]
    exact atSame rfl (by omega)
  rw [show 22*(k+1)=22*k+21+1 by omega,state,step,write,
    show (tailProgram p j (22*k+21)).1=6 from m,if_pos (by decide)]
  apply Prod.ext
  · dsimp only
    rw [later]
    exact v
  dsimp only
  rw [later]
  exact w.trans ((show ∀a b : Bool,xor a b=Gate.result (gate 6) a b by decide) _ _)

theorem elapsed (x : Row) (j k : Nat) (v : Bool) :
    later (restart x j v) k=
      fun i => run (changed x j v) (185555+188760*k) (Stream.Reader.path (tick (j+1+k))+i) := by
  have e : put (view x (writeTick j)) 517 v=
      DrumMirror.Rail.shift (changed x j v) (-Stream.Reader.path (writeTick j)) := by
    funext i
    rw [put,DrumMirror.Rail.shift,changed,put]
    split <;> split
    · rfl
    · omega
    · omega
    rw [view]
    exact atSame rfl (by omega)
  funext i
  rw [later,restart,e,← frame_add]
  unfold frame
  rw [translate,← run_add,DrumMirror.Rail.shifted]
  unfold Stream.Reader.path writeTick tick
  exact atSame (by omega) (by omega)

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

/-- An equation between two physical observations of one unedited row.
The new generated pair enters the next transition as its two operands. -/
theorem reuse :
    let x := row (program fs s) a b tail
    let z := view x (tick j)
    let y := view x (tick (j+1))
    (y 76,y 81)=fs (j+1) (s (j+1)) (z 76) (z 81) := by
  have h := pair fs s a b tail j
  dsimp only at h ⊢
  rw [pair,runState]
  exact congrArg (fun q : Pair => fs (j+1) (s (j+1)) q.1 q.2) h.symm

theorem injected (v : Bool) (n : Nat) :
    let p := program fs s
    let q := runState fs s a b (j+1)
    Held (restart (row p a b tail) j v) (tape p (22*(j+1)) n) 690 (wide q.1 v) := by
  let p := program fs s
  have h := ready p a b tail (22*j+21) n
  have m : (p (22*j+21)).1=6 := (boundary ..).mpr (by omega)
  rw [issued,script,m,if_pos (by decide)] at h
  have r := Gate.overwrite (g:=6) h false v
  have e : frame (origin p a b tail (22*j+21)) 579=view (row p a b tail) (writeTick j) := by
    funext i
    rw [origin,← frame_add,frame,view,row,DrumMirror.Rail.shifted,Stream.Reader.path,writeTick]
    exact atSame (by omega) (by omega)
  have y : (state p a b (22*j+21)).2=(runState fs s a b (j+1)).1 := by
    rw [← trajectory,show 22*(j+1)=22*j+21+1 by omega,state]
    rfl
  rw [Lamp.replace,Lamp.physical,e,y,show 22*j+21+1=22*(j+1) by omega] at r
  exact r

/-- Diagnostic comparison. Set the generated second bit to v at its
one-cell port. Every subsequent group follows the same tables and
the same fresh inputs, with only this one register value replaced. -/
theorem future (v : Bool) (k : Nat) :
    let x := row (program fs s) a b tail
    let y := changed x j v
    let z : Row := fun i => run y (185555+188760*k) (Stream.Reader.path (tick (j+1+k))+i)
    let q := runState fs s a b (j+1)
    observes z=true ∧ (z 76,z 81)=
      runState (remaining fs (j+1)) (remaining s (j+1)) q.1 v (k+1) := by
  have h := continueRead (p:=program fs s) (j:=22*(j+1))
    (a:=(runState fs s a b (j+1)).1) (b:=v)
    (injected fs s a b tail j v) k ((boundary ..).mpr (by omega))
  rw [elapsed,shiftedProgram,trajectory] at h
  exact h

end Rule30.DrumEast.Lamp.Branch
