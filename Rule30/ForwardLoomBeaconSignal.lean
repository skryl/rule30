import Rule30.ForwardLoomBeaconLine

/-! Arrival from the occupied port and silence from the empty
port. The other raw jobs can be arbitrary. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (lay)
open Watched.Control.Seven.Edge.Sound.Port (West)
open Watched.Control (First)

def lag (n t : Nat) := t+1677*depth n

def Sent (x : Row) (n t : Nat) :=
  First x (lag n t) ∧ Canal.Pulse (run x (lag n t)) 0

def Quiet (x : Row) := ¬Watched.alarm.eventually x

def position (n : Nat) (b : Bool) := epoch n+age (some b)

def answer (x : Row) (n : Nat) (b : Bool) := run x (position n b)

def post (x : Row) (n : Nat) (b : Bool) :=
  flip (answer x n b) (site n+37+↑(age (some b)))

def Inlet (x : Row) (n : Nat) (v : Bool) :=
  West (run (board (site n) v) (age (some v))) x (site n+400)

variable {x y : Row} {n t k d : Nat} {b i : Int} {v : Bool}

theorem reversed (a : West x y b) (j : Int) : West (flip x j) (flip y j) b := by
  intro i l
  by_cases e : i=j
  · subst i
    simp [Rotor.Front.Pair.Compass.Queue.Tower.Sentry.flip,Rotor.Front.Pair.Compass.Queue.Tower.trial,a _ l]
  simp [Rotor.Front.Pair.Compass.Queue.Tower.Sentry.flip,Rotor.Front.Pair.Compass.Queue.Tower.trial,e,a _ l]

theorem block (a : Canal.Off x (site n)) : Quiet x := by
  rintro ⟨i,f⟩
  have h := a (13*depth n) i
  rw [show site n-41*↑(13*depth n:Nat)=0 by unfold site Canal.Compare.origin;omega] at h
  exact h ((Canal.atZero _).mp f)

theorem arrive (a : Canal.trace x (site n+↑(41*k:Nat)) t d)
    (b : Canal.Pulse (run x d) (site n+↑(41*k:Nat))) :
    Sent x n (d+129*k) := by
  have h := Canal.deliver a b (13*depth n+k)
  rw [show site n+↑(41*k:Nat)-41*↑(13*depth n+k:Nat)=0 by
      unfold site Canal.Compare.origin;omega,
    show d+129*(13*depth n+k)=lag n (d+129*k) by unfold lag;omega] at h
  exact ⟨⟨(Canal.atZero _).mpr h.1.1,fun i l f => h.1.2 i l ((Canal.atZero _).mp f)⟩,h.2⟩

theorem advance (a : Canal.trace x (site n) t d)
    (b : Canal.Pulse (run x d) (site n)) : Sent x n d := by
  simpa using arrive (n:=n) (k:=0) (by simpa using a : Canal.trace x
    (site n+↑(41*0:Nat)) t d) (by simpa using b)

theorem Preset.inlet (a : Preset x n v) : Inlet (answer x n v) n v := by
  have u := a.reached.move (age (some v))
  rw [answer,position,run_add]
  exact u.trim (by cases v <;> simp [age,delay,bit] <;> omega)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem Inlet.send (a : Inlet x n true) : Sent x n 407 := by
  rw [Inlet,show age (some true)=98 by rfl,sender] at a
  have h := output (t:=5) (z:=0x3785082c9808acf08) (u:=149) (by decide +kernel)
    (b:=site n+82) (a.trim (by omega))
  exact arrive (k:=2) h.1 h.2

theorem Inlet.suppress (a : Inlet x n true) : Quiet (flip x (site n+135)) := by
  rw [Inlet,show age (some true)=98 by rfl,sender] at a
  have h := reversed a (site n+135)
  rw [show site n+135=site n+82+1+↑(52:Nat) by omega,Canal.complement] at h
  have q := hold (t:=5) (z:=0x3785082c9808acf08 ^^^ 2^52) (u:=177)
    (by decide +kernel) (b:=site n+82) (h.trim (by omega))
  rintro ⟨i,f⟩
  have g := q (13*depth n+2) i
  rw [show site n+82-41*↑(13*depth n+2:Nat)=0 by unfold site Canal.Compare.origin;omega,
    show site n+82+1+↑(52:Nat)=site n+135 by omega] at g
  exact g ((Canal.atZero _).mp f)

theorem Inlet.stop (a : Inlet x n false) : Quiet x := by
  rw [Inlet,show age (some false)=6 by rfl,Beacon.stop] at a
  exact block (hold (t:=6) (z:=0xde10de7b18f19c) (u:=228) (by decide +kernel)
    (a.trim (by omega)))

theorem Inlet.raise (a : Inlet x n false) : Sent (flip x (site n+43)) n 109 := by
  rw [Inlet,show age (some false)=6 by rfl,Beacon.stop] at a
  have h := reversed a (site n+43)
  rw [show site n+43=site n+1+↑(42:Nat) by omega,Canal.complement,
    show site n+1+↑(42:Nat)=site n+43 by omega] at h
  have q := output (t:=6) (z:=0xde10de7b18f19c ^^^ 2^42) (u:=109)
    (by decide +kernel) (b:=site n) (h.trim (by omega))
  exact advance q.1 q.2

theorem Inlet.adjacent (a : Inlet x n false) : Sent (flip x (site n+42)) n 109 := by
  rw [Inlet,show age (some false)=6 by rfl,Beacon.stop] at a
  have h := reversed a (site n+42)
  rw [show site n+42=site n+1+↑(41:Nat) by omega,Canal.complement,
    show site n+1+↑(41:Nat)=site n+42 by omega] at h
  have q := output (t:=6) (z:=0xde10de7b18f19c ^^^ 2^41) (u:=109)
    (by decide +kernel) (b:=site n) (h.trim (by omega))
  exact advance q.1 q.2

end Rule30.ForwardLoom.Beacon
