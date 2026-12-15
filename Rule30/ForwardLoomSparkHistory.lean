import Rule30.ForwardLoomSparkGhost

/-! Follow the actual source trajectory using the one installed
Queue clock. At every legal launch up to the horizon a single real
cell reports emptiness. All earlier such cells are low. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state live reaches move)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (n : Nat) {w : Word} {i j : Nat}

def reader (w : Word) := clock n (launch 0 w)
def stamp (w : Word) (i : Nat) := (reader n w).P*elapsed program w i
def point (w : Word) (i : Nat) := tap (reader n w) i+↑(stamp n w i)

theorem raw (h : live program w (i+1)) :
    let c := reader n w
    let d := elapsed program w i
    let s := state program w i
    c.State s d ∧ c.parse (c.row d) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀v,c.RawMove (shape program) (c.row d) v ↔ v=u) ∧
      d+u=elapsed program w (i+1) ∧ c.State (CTS.next s) (d+u) :=
  move (loaded n (launch 0 w)) rfl h

theorem increasing (h : live program w j) (l : i<j) : stamp n w i<stamp n w j :=
  Nat.mul_lt_mul_of_pos_left
    (Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.earlier (loaded n (launch 0 w)) rfl h l)
    (reader n w).positive

theorem launched (a : live program w i) :
    let s := state program w i
    let c := reader n w
    c.parse (c.row (elapsed program w i)) (3*i) s.tape=true :=
  ((reader n w).parsed (n:=elapsed program w i) (reaches a).2 ..).mpr ⟨rfl,rfl⟩

theorem history (a : live program w i) (h : w.length=size n) (l : i≤index n) :
    run (code.row w) (stamp n w i) (point n w i)=true ↔ CTS.halted (state program w i) := by
  rw [encoded n _ h]
  have g := (localAt n (launch 0 w) l).physical (n:=elapsed program w i) (reaches a).2
  exact (iff_of_eq (congrArg (·=true) g)).trans (vacant ..)

theorem prior (l : j≤n+1) (b : i<index n) :
    let v := input n j
    run (code.row v) (stamp n v i) (point n v i)=false := by
  have a := earlier n l
  apply Bool.eq_false_iff.mpr
  exact fun e => a _ b ((history n (fun k r => a k (by omega)) (width n l) (Nat.le_of_lt b)).mp e)

theorem terminalStamp : stamp n (full n) (index n)=ticks n := by
  rw [stamp,reader,period,←ageEq];rfl

theorem terminalPoint : point n (full n) (index n)=key n := by
  rw [point,terminalStamp]
  exact located ..

theorem genuine :
    let w := full n
    let c := reader n w
    let i := index n
    live program w i ∧ CTS.halted (state program w i) ∧
    c.parse (c.row (age n)) (3*i) []=true ∧
    stamp n w i=ticks n ∧ point n w i=key n ∧
    run (code.row w) (stamp n w i) (point n w i)=true := by
  have a : live program (full n) (index n) := earlier n (Nat.le_refl _)
  have b := launched n a
  dsimp only at b
  rw [terminal,←ageEq] at b
  exact ⟨a,terminal n,b,terminalStamp n,terminalPoint n,
    (history n a (width n (Nat.le_refl _)) (Nat.le_refl _)).mpr (terminal n)⟩

end Rule30.ForwardLoom.Spark.Source
