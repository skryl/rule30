import Rule30.ForwardLoomGridResult

/-! Every legal launch through the selected horizon has a
calibrated local emptiness bit. On each accepting tape the actual
first empty launch is precisely the one opening the receiver. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state live reaches move)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Spark.Source (program)
open Spark (tap)

def stamp (n i j k : Nat) := (clock n i j).P*elapsed program (input n i j) k
def point (n i j k : Nat) := tap (clock n i j) k+↑(stamp n i j k)

variable (n : Nat) {i j k r : Nat}

theorem raw (a : live program (input n i j) (k+1)) :
    let w := input n i j
    let c := clock n i j
    let d := elapsed program w k
    let s := state program w k
    c.State s d ∧ c.parse (c.row d) (3*k) s.tape=true ∧
    ∃u,0<u ∧ (∀v,c.RawMove (Rotor.Front.Pair.Compass.Queue.Fast.shape program) (c.row d) v ↔ v=u) ∧
      d+u=elapsed program w (k+1) ∧ c.State (CTS.next s) (d+u) :=
  move (loadedClock n i j) rfl a

theorem increasing (a : live program (input n i j) r) (b : k<r) :
    stamp n i j k<stamp n i j r :=
  Nat.mul_lt_mul_of_pos_left
    (Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.earlier (loadedClock n i j) rfl a b)
    (clock n i j).positive

theorem launched (a : live program (input n i j) k) :
    let w := input n i j
    let s := state program w k
    let c := clock n i j
    c.parse (c.row (elapsed program w k)) (3*k) s.tape=true :=
  ((clock n i j).parsed (n:=elapsed program (input n i j) k) (reaches a).2 ..).mpr ⟨rfl,rfl⟩

theorem history (h : i≤n) (l : j≤n) (b : k≤index n i) :
    run (code.row (input n i j)) (stamp n i j k) (point n i j k)=true ↔
      CTS.halted (state program (input n i j) k) := by
  rw [encoded n h l]
  have a : live program (input n i j) k := fun _ d => earlier n h l _ (by omega)
  have g := (localAt n h j b).physical (n:=elapsed program (input n i j) k) (reaches a).2
  exact (iff_of_eq (congrArg (·=true) g)).trans (Spark.vacant ..)

theorem notYet (h : i≤n) (l : j≤n) (b : k<index n i) :
    run (code.row (input n i j)) (stamp n i j k) (point n i j k)=false := by
  apply Bool.eq_false_iff.mpr
  exact fun e => earlier n h l _ b ((history n h l (Nat.le_of_lt b)).mp e)

theorem terminalStamp (h : i≤n) : stamp n i i (index n i)=ticks n i := by
  rw [stamp,period,timing n h,ageEq n h];rfl

theorem terminalPoint (h : i≤n) : point n i i (index n i)=key n i := by
  rw [point,terminalStamp n h];exact located ..

theorem genuine (h : i≤n) :
    let w := matched n i
    let c := clock n i i
    let k := index n i
    live program w k ∧ CTS.halted (state program w k) ∧
    c.parse (c.row (age n i)) (3*k) []=true ∧
    stamp n i i k=ticks n i ∧ point n i i k=key n i ∧
    run (code.row w) (stamp n i i k) (point n i i k)=true := by
  have a := earlier n h h
  have b := launched n a
  dsimp only at b
  change (clock n i i).parse ((clock n i i).row (elapsed program (matched n i) (index n i)))
    (3*index n i) (state program (matched n i) (index n i)).tape=true at b
  rw [terminal n h,←ageEq n h] at b
  exact ⟨a,terminal n h,b,terminalStamp n h,terminalPoint n h,
    (history n h h (Nat.le_refl _)).mpr (terminal n h)⟩

end Rule30.ForwardLoom.Grid
