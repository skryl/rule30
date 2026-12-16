import Rule30.TrackChimeRayLock

/-! An external sequencer chooses when to listen and sample. The
scanner's position follows only its current position, local voltage
and finite clock control. A single trajectory obtains all commands. -/
namespace Rule30.TrackChime.Ray
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Spur.Walker (Hands)
open Short (Choices)
set_option Elab.async false
set_option maxHeartbeats 90000

structure UnitState where
  hands : Hands
  cursor : Cursor

variable (p : CTS.Program) (w : Word) (c : Choices)

def issue (i : Nat) (v : Hands) :=
  Cone.epoch (Cone.due p w i v) (Cone.half p w i) (c.one i)+4*Cone.half p w i

def date (i : Nat) (v : Hands) :=
  Cone.partner (Cone.due p w i v) (Cone.half p w i) (c.two i)

variable (x : Row)

def scan (i : Nat) (z : UnitState) (t : Nat) :=
  let r := issue p w c i z.hands
  sweep x r (arm z.cursor) (t-r)

def voltage (i : Nat) (z : UnitState) (t : Nat) :=
  run x t (scan p w c x i z t).site

def query (i : Nat) (z : UnitState) :=
  let t := date p w c i z.hands
  let q := Cone.half p w i
  let a := voltage p w c x i z
  decode (a t) (a (t+2*q)) (a (t+4*q))

def advance (i : Nat) (z : UnitState) : UnitState :=
  let a := query p w c x i z
  let v := Penta.Observer.advance p i z.hands (a.getD false) a.isNone
  ⟨v,scan p w c x i z (issue p w c (i+1) v)⟩

def walk : Nat → UnitState
  | 0 =>
    let v := (⟨launch 0 w,limit 0 w⟩ : Hands)
    ⟨v,sweep x 0 (east 0 (-1)) (issue p w c 0 v)⟩
  | i+1 => advance p w c x i (walk i)

def read (i : Nat) := query p w c x i (walk p w c x i)
def start (i : Nat) := issue p w c i (walk p w c x i).hands
def time (i : Nat) := date p w c i (walk p w c x i).hands
def follow (i t : Nat) := scan p w c x i (walk p w c x i) t
def cell (i t : Nat) := voltage p w c x i (walk p w c x i) t

theorem free (t : Nat) : sweep x 0 (east 0 (-1)) t=east t (-1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sweep,ih]
    have v := cruise 0 t (-1) (run x (0+t) (east t (-1)).site)
    simp only [Nat.zero_add] at v ⊢
    exact v

def reference (i : Nat) : UnitState :=
  ⟨Cone.walk p w (Cone.row p w) c i,
    east (launchAt p w c i) (-1-↑(previous p w i))⟩

theorem firstDate (i : Nat) : issue p w c i (reference p w c i).hands=launchAt p w c i := by
  unfold issue launchAt Cone.left Cone.start reference
  rfl

theorem secondDate (i : Nat) : date p w c i (reference p w c i).hands=sampleAt p w c i := by
  unfold date sampleAt Cone.right Cone.start reference
  rfl

theorem trace (i t : Nat) (l : sampleAt p w c i≤t) :
    scan p w c (Cone.row p w) i (reference p w c i) t=east t (track p w i) := by
  simp only [scan,firstDate]
  exact locked p w c i t l

theorem reading (i t : Nat) (l : sampleAt p w c i≤t) :
    voltage p w c (Cone.row p w) i (reference p w c i) t=raw p w i t := by
  rw [voltage,trace _ _ _ _ _ l]
  rfl

theorem recover (i : Nat) :
    query p w c (Cone.row p w) i (reference p w c i)=(line p w i).head? := by
  simp only [query,secondDate]
  rw [reading _ _ _ _ _ (by omega),reading _ _ _ _ _ (by omega),reading _ _ _ _ _ (by omega)]
  exact clear _ _ _ _

theorem handsEq (i : Nat) :
    Penta.Observer.advance p i (reference p w c i).hands
      ((query p w c (Cone.row p w) i (reference p w c i)).getD false)
      (query p w c (Cone.row p w) i (reference p w c i)).isNone=(reference p w c (i+1)).hands := by
  rw [recover,←Cone.actual p w c i]
  simp only [reference,Cone.read,Cone.walk]

theorem align (i : Nat) :
    scan p w c (Cone.row p w) i (reference p w c i)
      (issue p w c (i+1) (reference p w c (i+1)).hands)=(reference p w c (i+1)).cursor := by
  have f := (timing p w c i).2
  have r : track p w i= -1-↑(previous p w (i+1)) := by
    have := (bounds p w i).2.2
    rw [previous]
    omega
  rw [firstDate,trace _ _ _ _ _ (by omega),r]
  rfl

theorem advanceAt (i : Nat) :
    advance p w c (Cone.row p w) i (reference p w c i)=reference p w c (i+1) := by
  simp only [advance,handsEq,align]

theorem synced (i : Nat) : walk p w c (Cone.row p w) i=reference p w c i := by
  induction i with
  | zero =>
    simp only [walk,free,reference,Cone.walk,launchAt,Cone.left,Cone.start,issue,previous,Int.natCast_zero,Int.sub_zero]
  | succ i ih => rw [walk,ih,advanceAt]

theorem head (i : Nat) :
    read p w c (Cone.row p w) i=(line p w i).head? := by
  rw [read,synced,recover]

end Rule30.TrackChime.Ray
