import Rule30.CompassBellPortRoute

/-!
One external cursor. At each opening compute a trip from the row,
then count ticks along the trip. The alarm itself receives only
the current address and raw cells. The cursor does not change them.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

structure Cursor where
  path : Trip
  tick : Nat

def fresh (B : Nat) (x : Row) (t : Nat) : Cursor :=
  ⟨observe (B+2*t) (frame x t),0⟩

def cursor (B : Nat) (x : Row) : Nat → Cursor
  | 0 => fresh B x 0
  | t+1 =>
    let r := cursor B x t
    if r.tick+1<r.path.stop then ⟨r.path,r.tick+1⟩ else fresh B x (t+1)

def position (B : Nat) (x : Row) (t : Nat) :=
  let r := cursor B x t
  r.path.atTick r.tick

variable {B : Nat} {x : Row} {t : Nat} {a : Trip}

theorem stay (h : cursor B x t=⟨a,0⟩) {i : Nat} (lt : i<a.stop) :
    cursor B x (t+i)=⟨a,i⟩ := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Nat.add_succ,cursor,ih (by omega)]
    exact if_pos lt

theorem release (h : cursor B x t=⟨a,0⟩) (pos : 0<a.stop) :
    cursor B x (t+a.stop)=fresh B x (t+a.stop) := by
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a.stop≠0)
  rw [e,Nat.add_succ,cursor,stay h (by omega)]
  exact if_neg (by dsimp; omega)

def steps (p : Target) (w : Word) : Nat → Word
  | 0 => w
  | n+1 => nextWord p n (steps p w n)

def tick (p : Target) (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => tick p w n+(move p n (steps p w n)).stop

def initial (p : Target) (w : Word) := (encode p).row w
def limit (p : Target) (w : Word) := radius (tag p w) (date p 0 w)

variable (p : Target) (w : Word)

theorem ages (j : Nat) :
    date p 0 w+tick p w j=date p j (steps p w j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tick,←Nat.add_assoc,ih,nextDate,steps]

theorem holds (j : Nat) :
    frame (initial p w) (tick p w j)=row p j (steps p w j) w := by
  rw [initial,encoded,←Ruler.add,ages,row]

theorem seen (j : Nat) :
    fresh (limit p w) (initial p w) (tick p w j)=⟨move p j (steps p w j),0⟩ := by
  rw [fresh,holds,live]
  have l := ages p w j
  rw [limit,show radius (tag p w) (date p 0 w)+2*tick p w j=
    radius (tag p w) (date p j (steps p w j)) by unfold radius;omega]
  exact support _ _

theorem opening (j : Nat) :
    cursor (limit p w) (initial p w) (tick p w j)=⟨move p j (steps p w j),0⟩ := by
  induction j with
  | zero => exact seen p w 0
  | succ j ih =>
    rw [←seen,tick,release ih (duration ..)]

theorem visit (j i : Nat) (h : i<(move p j (steps p w j)).stop) :
    position (limit p w) (initial p w) (tick p w j+i)=(move p j (steps p w j)).atTick i := by
  rw [position,stay (opening p w j) h]

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
