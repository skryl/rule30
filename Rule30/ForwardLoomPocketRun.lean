import Rule30.ForwardLoomPocketWatch

/-! The same rows carry a parsed cyclic tag run. The open
key on a halting input sits on the actual final empty tap. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide hiding walk
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4000
open Focus.Path (elapsed live reaches move)
open Fast (shape)
variable (a b : Bool) {i j : Nat}

def core := (rig a).clock 0 (launch 0 [a,b])
def reader := Near.retime (duration a) (core a b)
def stamp (j : Nat) := 8*elapsed program [a,b] j
def point (j : Nat) := tap (reader a b) j+↑(stamp a b j)

theorem mounted : (core a b).x=full.row [a,b] := by
  rw [core,Mount.wrapper,Lens.factor,physical]
  simp

theorem installed : (reader a b).x=board a b := by
  rw [board,layout,reader]
  exact congrArg (Near.slide (duration a)) (mounted a b)

theorem loaded : (reader a b).Loaded program :=
  Near.programmed _ _ (((rig a).saved 0 (launch 0 [a,b]) (shape program).sum).trans loadedMedium)

theorem increasing (h : live program [a,b] j) (l : i<j) : stamp a b i<stamp a b j :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded a b) rfl h l) (by decide)

theorem movement (h : live program [a,b] (i+1)) :
    let c := reader a b
    let d := elapsed program [a,b] i
    let s := machine a b i
    c.State s d ∧ c.parse (c.row d) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀v,c.RawMove (shape program) (c.row d) v ↔ v=u) ∧
      d+u=elapsed program [a,b] (i+1) ∧ c.State (CTS.next s) (d+u) :=
  move (loaded a b) rfl h


theorem history (h : live program [a,b] i) (e : i≤stop a) :
    run (board a b) (stamp a b i) (point a b i)=true ↔ CTS.halted (machine a b i) := by
  have m : i≤3 := Nat.le_trans e (by cases a <;> decide)
  have u : Local empty (core a b) i :=
    (rig a).light 0 (launch 0 [a,b]) e (prepared i m)
  have g := u.physical (n:=elapsed program [a,b] i) (reaches h).2
  rw [←installed,point,tap,reader,Near.sameInput]
  exact (iff_of_eq (congrArg (·=true) g)).trans (vacant ..)

theorem terminal : stamp a false (stop a)=duration a := by
  cases a <;> decide +kernel

theorem endpoint : point a false (stop a)=pin a := by
  have e : tap (core a false) (stop a)+↑(duration a)=probe (duration a) :=
    (rig a).point 0 (launch 0 [a,false])
  have h := Near.sensor (duration a)
  rw [whereAt,Cable.Oscillator.coordinate,←geometry] at h
  rw [point,terminal,tap,reader,Near.taps]
  unfold tap at e
  omega

theorem highAtEnd : run (board a false) (duration a) (pin a)=true := by
  rw [←endpoint,←terminal]
  exact (history a false (before a false) (Nat.le_refl _)).mpr (emptyAt a)

end Rule30.ForwardLoom.Spark.Pocket
