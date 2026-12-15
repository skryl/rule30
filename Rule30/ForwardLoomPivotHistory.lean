import Rule30.ForwardLoomPivotResult

/-! Raw unique waits of the whole computation, including the
variable number of prefix writes. The translated opening takes
its value from the same cell as the terminal empty parse. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live reaches move)
open Rotor.Front.Pair.Compass.Queue.Fast renaming shape → rawShape
open Rotor.Front.Pair.Compass.Queue (launch)
open Spark (tap vacant)
open Spark.Source (program)

def active (n i j : Nat) (s : Bits) := clock n i (pre s) (tail n i j)
def stamp (n i j : Nat) (s : Bits) (d : Nat) := period n*Path.elapsed program (input n i j s) d
def point (n i j : Nat) (s : Bits) (d : Nat) := tap (active n i j s) d+↑(stamp n i j s d)

variable (n : Nat) {s : Bits} {i j d k : Nat}

theorem raw (a : live program (input n i j s) (d+1)) :
    let c := active n i j s
    let t := Path.elapsed program (input n i j s) d
    let b := state program (input n i j s) d
    c.State b t ∧ c.parse (c.row t) (3*d) b.tape=true ∧
    ∃u,0<u ∧ (∀v,c.RawMove (rawShape program) (c.row t) v ↔ v=u) ∧
      t+u=Path.elapsed program (input n i j s) (d+1) ∧ c.State (CTS.next b) (t+u) :=
  move (c:=active n i j s) (literal n i (pre s) (tail n i j)) rfl a

theorem increasing (a : live program (input n i j s) k) (l : d<k) :
    stamp n i j s d<stamp n i j s k :=
  Nat.mul_lt_mul_of_pos_left
    (Path.earlier (c:=active n i j s) (literal n i (pre s) (tail n i j)) rfl a l)
    (positive n)

theorem launched (a : live program (input n i j s) d) :
    let c := active n i j s
    c.parse (c.row (Path.elapsed program (input n i j s) d)) (3*d)
      (state program (input n i j s) d).tape=true :=
  ((active n i j s).parsed (n:=Path.elapsed program (input n i j s) d) (reaches a).2 ..).mpr
    ⟨rfl,rfl⟩

theorem history (h : valid n i s) (l : i≤n) (b : j≤i) (p : d≤index n) :
    run (code.row (input n i j s)) (stamp n i j s d) (point n i j s d)=true ↔
      CTS.halted (state program (input n i j s) d) := by
  have a : live program (input n i j s) d := fun k f => earlier n h l b k (by omega)
  have g := (light n i (pre s) (tail n i j) (width n h) l p).physical
    (n:=Path.elapsed program (input n i j s) d) (reaches a).2
  rw [pace] at g
  rw [installed n h l (Nat.le_trans b l),wrapped]
  exact (iff_of_eq (congrArg (·=true) g)).trans (vacant ..)

theorem clearCell (h : valid n i s) (l : i≤n) (b : j≤i) (p : d<index n) :
    run (code.row (input n i j s)) (stamp n i j s d) (point n i j s d)=false :=
  Bool.eq_false_iff.mpr (fun e => earlier n h l b _ p
    ((history n h l b (Nat.le_of_lt p)).mp e))

theorem terminalStamp (h : valid n i s) (l : i≤n) : stamp n i i s (index n)=ticks n i (pre s) :=
  congrArg (period n * ·) (elapsedAt n h l)

theorem terminalPoint (h : valid n i s) (l : i≤n) : point n i i s (index n)=pin n i (pre s) := by
  rw [point,terminalStamp n h l]
  exact position n i _ _ (width n h) l

theorem genuine (h : valid n i s) (l : i≤n) :
    let w := full n i s
    let c := active n i i s
    let d := index n
    live program w d ∧ CTS.halted (state program w d) ∧
    c.parse (c.row (age n i (pre s))) (3*d) []=true ∧
    stamp n i i s d=ticks n i (pre s) ∧ point n i i s d=pin n i (pre s) ∧
    release n i i s (pin n i (pre s))=true := by
  have a := first n h l
  have b := launched n (s:=s) (i:=i) (j:=i) (d:=index n) a.2
  have d : (state program (input n i i s) (index n)).tape=[] := a.1
  dsimp only at b
  rw [d,show input n i i s=full n i s from rfl,elapsedAt n h l] at b
  exact ⟨a.2,a.1,b,terminalStamp n h l,terminalPoint n h l,
    (bit n h l (Nat.le_refl _)).mpr rfl⟩

end Rule30.ForwardLoom.Pivot
