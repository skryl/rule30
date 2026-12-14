import Rule30.CompassFourSerialLogic

/-!
A uniform five-return operation on three stored cells. The first
two samples of a single stationary column determine which cells
change. A third sample completes the readout. Every sample arrives
before the operation ends. The same interface reads the new record
in the next operation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
open Ruler
open Arithmetic (Tape)

structure Cells where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

def cells (x : Row) (i : Nat) : Cells :=
  ⟨x (ray i),x (ray (i+1)),x (ray (i+2))⟩

structure Gate where
  select : Bool
  left : Bool
  right : Bool
  inverted : Bool
  deriving DecidableEq, Repr

def gate (v : View) (i : Nat) : Gate :=
  ⟨v.signal i (trigger i) 0,
    v.signal i (setting i).slot 0,v.signal i (setting i).slot 1,(setting i).inverted⟩

def Gate.choose (g : Gate) (a b : Bool) := g.inverted ^^ ((a==g.left) && (b==g.right))

def Gate.apply (g : Gate) (old : Cells) (a b : Bool) : Cells :=
  ⟨!old.a,old.b ^^ (a==g.select),old.c ^^ g.choose a b⟩

def duration (i : Nat) := interval i*5
def sample (x : Row) (i m : Nat) := collect x i (duration i*m)
def row (x : Row) (i m : Nat) := frame x (duration i*m)
def readout (x : Row) (i m : Nat) : Cells :=
  let v := unpack i 3 (sample x i m)
  ⟨v 0,v 1,v 2⟩

theorem gate.second (v : View) (i n : Nat) :
    (v.signal i n 0 == (gate v i).select)=change i n 1 := by
  rw [change.second]
  exact v.one _ _ _ (trigger.lt _)

theorem gate.third (v : View) (i n : Nat) :
    (gate v i).choose (v.signal i n 0) (v.signal i n 1)=change i n 2 := by
  rw [change.third,Setting.fires,Gate.choose]
  simp only [gate,v.two i n _ (setting.correct _).1]

theorem deadline (i : Nat) :
    distance i<distance (i+1) ∧ distance (i+1)<distance (i+2) ∧
    distance (i+2)<duration i := by
  refine ⟨distance.order (by omega),distance.order (by omega),?_⟩
  have a := (distance.bounds (i+2)).2
  have b : 12<interval i := by
    have := Nat.two_pow_pos i
    unfold interval
    omega
  rw [scaled,show 2^2=4 by decide] at a
  unfold duration
  omega

theorem observed (x : Row) (i m k : Nat) :
    sample x i m k=run x (duration i*m+distance (i+k)) (duration i*m:Nat) := rfl

variable {x : Row} {i w n : Nat}

theorem Record.row (h : Record x i w n) (m : Nat) :
    Record (Scan.row x i m) i w (n+5*m) := by
  rw [Scan.row,duration,Nat.mul_assoc]
  exact h.after _

private theorem Record.cells (h : Record x i w n) (hw : 3≤w) :
    Scan.cells x i=⟨parallel.signal i n 0,parallel.signal i n 1,parallel.signal i n 2⟩ := by
  rw [← h.equal parallel (k:=0) (by omega),← h.equal parallel (k:=1) (by omega),
    ← h.equal parallel (k:=2) (by omega)]
  rfl

theorem Record.execute (h : Record x i w n) (hw : 3≤w) (v : View) :
    Scan.cells (frame x (duration i)) i=(gate v i).apply (Scan.cells x i)
      (v.word i x 0) (v.word i x 1) := by
  have flip : parallel.signal i (n+5) 0=(!parallel.signal i n 0) :=
    (show ∀ a b : Bool, (a ^^ b)=true → b=(!a) by decide) _ _ (change.first i n)
  rw [duration,(h.after 5).cells hw,h.cells hw,h.equal v (k:=0) (by omega),
    h.equal v (k:=1) (by omega),Gate.apply,gate.second,gate.third,flip,change,change]
  simp

theorem Record.direct (h : Record x i w n) (hw : 3≤w) (m : Nat) :
    readout x i m=Scan.cells (Scan.row x i m) i := by
  have r := h.trim hw
  have e (k : Nat) (hk : k<3) : unpack i 3 (sample x i m) k=Scan.row x i m (ray (i+k)) := by
    rw [sample,Scan.row,duration,Nat.mul_assoc]
    exact r.read _ _ hk
  rw [readout]
  simp only [e 0 (by decide),e 1 (by decide),e 2 (by decide)]
  rfl

theorem Record.physical (h : Record x i w n) (hw : 3≤w) (m : Nat) :
    Scan.cells (Scan.row x i (m+1)) i=(gate parallel i).apply (Scan.cells (Scan.row x i m) i)
      (Scan.row x i m (ray i)) (Scan.row x i m (ray (i+1))) := by
  rw [Scan.row,Nat.mul_succ,add]
  exact (h.row m).execute hw parallel

/-- Read, decide, update, and read the updated record again.
The raw sample column stays at the same site for each operation.
At the next operation it has moved by exactly the common duration. -/
theorem Record.transaction (h : Record x i w n) (hw : 3≤w) (m : Nat) :
    readout x i (m+1)=(gate Scan.serial i).apply (readout x i m)
      (sample x i m 0) (sample x i m 1) := by
  rw [h.direct hw,h.direct hw,Scan.row,Nat.mul_succ,add,sample,collect.eq]
  exact (h.row m).execute hw Scan.serial

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
