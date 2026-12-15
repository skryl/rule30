import Rule30.ForwardLoomCadenceResult

/-! Every actual launch, including all prefixes with interleaved
writes, uses one Queue clock. The first empty parse on a positive
occurs at the very cell accepted by the translated opening. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live reaches move)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Fast renaming shape → rawShape
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (tap vacant)
open Spark.Source (program)

def active (n j : Nat) (s : Flags) := clock n (pad s) (tail n j)
def stamp (n j : Nat) (s : Flags) (i : Nat) := period n*Path.elapsed program (input n j s) i
def point (n j : Nat) (s : Flags) (i : Nat) := tap (active n j s) i+↑(stamp n j s i)

variable (n : Nat) {s : Flags} {i j k : Nat}

theorem initialAge (h : valid n s) (j : Nat) :
    (active n j s).E=launch 0 (input n j s) :=
  origin n _ _ (width h)

theorem raw (h : valid n s) (a : live program (input n j s) (i+1)) :
    let c := active n j s
    let d := Path.elapsed program (input n j s) i
    let b := state program (input n j s) i
    c.State b d ∧ c.parse (c.row d) (3*i) b.tape=true ∧
    ∃u,0<u ∧ (∀v,c.RawMove (rawShape program) (c.row d) v ↔ v=u) ∧
      d+u=Path.elapsed program (input n j s) (i+1) ∧ c.State (CTS.next b) (d+u) :=
  move (c:=active n j s) (literal n (pad s) (tail n j)) (initialAge n h j) a

theorem increasing (h : valid n s) (a : live program (input n j s) k) (l : i<k) :
    stamp n j s i<stamp n j s k :=
  Nat.mul_lt_mul_of_pos_left
    (Path.earlier (c:=active n j s) (literal n (pad s) (tail n j)) (initialAge n h j) a l)
    (positive n)

theorem atAge (h : valid n s) (a : live program (input n j s) i) :
    (active n j s).E+Path.elapsed program (input n j s) i=
      launch (3*i) (state program (input n j s) i).tape := by
  rw [initialAge n h];exact (reaches a).2

theorem launched (h : valid n s) (a : live program (input n j s) i) :
    let c := active n j s
    c.parse (c.row (Path.elapsed program (input n j s) i)) (3*i)
      (state program (input n j s) i).tape=true :=
  ((active n j s).parsed (atAge n h a) ..).mpr ⟨rfl,rfl⟩

theorem history (h : valid n s) (l : j≤n+1) (b : i≤index n) :
    run (code.row (input n j s)) (stamp n j s i) (point n j s i)=true ↔
      CTS.halted (state program (input n j s) i) := by
  have a : live program (input n j s) i := fun k f => earlier n h l k (by omega)
  have g := (light n (pad s) (tail n j) b).physical (atAge n h a)
  rw [pace] at g
  rw [encoded n h l,wrapped]
  exact (iff_of_eq (congrArg (·=true) g)).trans (vacant ..)

theorem clearCell (h : valid n s) (l : j≤n+1) (b : i<index n) :
    run (code.row (input n j s)) (stamp n j s i) (point n j s i)=false :=
  Bool.eq_false_iff.mpr (fun e => earlier n h l _ b
    ((history n h l (Nat.le_of_lt b)).mp e))

theorem terminalStamp (h : valid n s) : stamp n (n+1) s (index n)=ticks n (pad s) :=
  congrArg (period n * ·) (duration n h)

theorem terminalPoint (h : valid n s) : point n (n+1) s (index n)=pin n (pad s) := by
  rw [point,terminalStamp n h]
  exact position n _ _ (width h)

theorem genuine (h : valid n s) :
    let w := full n s
    let c := active n (n+1) s
    let i := index n
    live program w i ∧ CTS.halted (state program w i) ∧
    c.parse (c.row (age n (pad s))) (3*i) []=true ∧
    stamp n (n+1) s i=ticks n (pad s) ∧ point n (n+1) s i=pin n (pad s) ∧
    release n (n+1) s (pin n (pad s))=true := by
  have a := first n h
  have b := launched n h (j:=n+1) (i:=index n) a.2
  have d : (state program (input n (n+1) s) (index n)).tape=[] := a.1
  dsimp only at b
  rw [d,show input n (n+1) s=full n s from rfl,duration n h] at b
  exact ⟨a.2,a.1,b,terminalStamp n h,terminalPoint n h,(bit n h (Nat.le_refl _)).mpr rfl⟩

end Rule30.ForwardLoom.Cadence
