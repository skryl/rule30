import Rule30.BobbinLogicTailTrioGuard

/-! A row acts on the live digit and regenerates a state guard
independently of the remaining control supply. The row gets a
fixed number of hundred-sweep slots for the whole finite table. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-- h is the control width. k budgets the common duration, independent
of the number of subsequent operations. -/
structure Command (h k : Nat) where
  next : Word
  width : next.length = h
  op : Factor.Op
  fits : 23*op.scale.twos + 39*op.scale.threes + 37*op.scale.fives ≤ 209+2300*k

abbrev Table (h k : Nat) := Word → Bool → Command h k

def wrap (a : Factor.Op) : Factor.Op :=
  ⟨⟨a.scale.twos,a.scale.threes,a.scale.fives+1⟩,5*a.add+3⟩

theorem low (a : Factor.Op) (x : Nat) :
    Factor.eval (wrap a) x = 5*Factor.eval a x + 3 := by
  simp only [Factor.eval,wrap,Factor.value,Nat.pow_succ]
  rw [←Nat.mul_assoc,Nat.mul_comm _ 5,Nat.mul_assoc,
    Nat.mul_add,Nat.add_assoc]

variable {h k : Nat}

def row (p : Table h k) (q : Word) (i : Site) : Factor.Op :=
  if i=2 then ⟨⟨8+100*k,1,0⟩,0⟩ else wrap (p q (decide (i=1))).op

def space (k : Nat) := 2+23*k
def count (k : Nat) := 46+50*space k
def ticks (k : Nat) := 100*(space k+1)

theorem entry (p : Table h k) (q : Word) (b : Bool) :
    row p q (index b) = wrap (p q b).op := by
  rw [row,if_neg (admissible b),show decide (index b=1)=b by cases b <;> decide]

theorem widthCost (p : Table h k) (q : Word) (b : Bool) :
    cost (row p q) (index b) ≤ ticks k := by
  have a := (p q b).fits
  rw [cost,entry,Factor.span,show (entering (index b)).length=36 by cases b <;> rfl,
      show grow.length=18 from rfl]
  simp only [wrap,ticks,space]
  omega

theorem durationRow (p : Table h k) (q : Word) : duration (row p q) = ticks k := by
  have c : cost (row p q) 2 = ticks k := by
    rw [cost,Factor.span,show (entering 2).length=59 from rfl,show grow.length=18 from rfl]
    simp only [row,↓reduceIte,ticks,space]
    omega
  have a : cost (row p q) 0 ≤ ticks k := widthCost p q false
  have b : cost (row p q) 1 ≤ ticks k := widthCost p q true
  rw [duration,c,Nat.max_eq_right b,Nat.max_eq_right a]

theorem restLength (n : Nat) : (rest n).length=1+2*n := by
  have w : (Action.rep [0,0] n).length=2*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Action.rep,List.length_append,ih,show ([0,0] : Tape).length=2 from rfl]
      omega
  rw [rest,List.length_append,w,show ([0] : Tape).length=1 from rfl]

theorem rowFits (p : Table h k) (q : Word) (b : Bool) :
    (fromChoice (row p q) (index b)).length = (rest (count k)).length := by
  have g := timing (row p q) (index b)
  rw [durationRow,input,List.length_append,
    show (entering (index b)).length=36 by cases b <;> rfl] at g
  rw [fromChoice,List.length_append,restLength,
    show (Trio.source (index b)).length=29 by cases b <;> rfl]
  unfold count ticks at *
  omega

def empties (k : Nat) := List.replicate (space k) false
def interior (k : Nat) := rest 46 ++ trace (empties k)
def runBits (k : Nat) (b : Bool) := b::empties k

theorem interiorLength (k : Nat) : (interior k).length=(rest (count k)).length := by
  rw [interior,List.length_append,restLength,traceLen,empties,List.length_replicate,
    restLength,count]
  omega

theorem localPath (k : Nat) (b : Bool) :
    trace (runBits k b) = history (index b) ++ interior k := by
  rw [runBits,trace,List.flatMap_cons,mode,quiet,interior,List.append_assoc]
  rfl

def enter (k : Nat) := lift (convert (rest (count k)) (interior k) [])
def leave (k : Nat) := lift (convert (interior k) (rest (count k)) [])

theorem adapt (k : Nat) (b : Bool) {u v : Tape}
    (g : Sends (trace (runBits k b)) u (trace (runBits k b)) v) :
    Sends (quiet (index b) (count k)) (enter k ++ u ++ leave k)
      (quiet (index b) (count k)) v := by
  rw [localPath] at g
  have l := interiorLength k
  have x := (lifted b _).thenRun (realizes _ _ [] l.symm)
  have y := (lifted b _).thenRun (realizes _ _ [] l)
  have a := (x.join g).join y
  rw [List.nil_append,List.append_nil] at a
  exact a

def renew (p : Table h k) (q : Word) (i : Site) :=
  guard (p q (decide (i=1))).next

def operation (p : Table h k) (q : Word) : Pair :=
  ⟨front (row p q) (count k) (fun i => (renew p q i).west) ++ leftLink ++ enter k,
    leave k ++ rightLink ++ back (row p q) (count k) (fun i => (renew p q i).east)⟩

theorem operationLayout (p : Table h k) (q : Word) (u : Tape) :
    (operation p q).load u =
      front (row p q) (count k) (fun i => (renew p q i).west) ++
      shell (enter k ++ u ++ leave k) ++
      back (row p q) (count k) (fun i => (renew p q i).east) := by
  simp only [operation,Pair.load,shell,List.append_assoc]

theorem regenerate (p : Table h k) (q : Word) (b : Bool) (x : Nat) {u v : Tape}
    (g : Sends (trace (runBits k b)) u (trace (runBits k b)) v) :
    turns (board ((operation p q).load u) (5*x+digit (index b))) (ticks k) =
      state (p q b).next v (Factor.eval (p q b).op x) := by
  have z := pass (row p q) (count k) (fun i => (renew p q i).west)
      (fun i => (renew p q i).east) (index b) (admissible b)
      (rowFits p q b) (adapt k b g) x
  have r : renew p q (index b)=guard (p q b).next := by
    rw [renew,show decide (index b=1)=b by cases b <;> decide]
  rw [durationRow,r,entry,low] at z
  rw [operationLayout]
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
