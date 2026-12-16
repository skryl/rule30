import Rule30.CompassQueueDiagonalSerial
import Rule30.CompassSirenWakeRun

/-!
From the fixed right half and the first n+1 ordinary samples at
site 0, recover every initial ray at or above −n. This determines
those rays at every later time, including generated-data crossings.
There is no restriction to the initial tape or to a preselected
visit. The reconstruction and the pulse interpreter are external.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal

open Pulse (Word)
open Ruler (frame)
open Plan (Target)
open CTS (Program)

variable (q : Program)

/-- Fill the initial row one site west at a time. At the next site
provisionally assume zero. The difference between its predicted
intercept and what arrived at site zero is the missing initial bit. -/
def fill (C : Column) : Nat → Row
  | 0 => fun i => if i>0 then (code q).row [] i else if i=0 then C 0 else false
  | n+1 =>
    let y := fill C n
    fun i => if i= -(↑(n+1:Nat):Int) then C (n+1) ^^ column y (n+1) else y i

def restore (C : Column) : Row := fun i => fill q C (-i).toNat i

/-- Every input has the same initial right half, fixed by the program. -/
theorem right (w : Word) (i : Int) (h : 0<i) :
    (code q).row w i=(code q).row [] i := by
  have e : body w=body []+body w := by rw [body];simp
  have u := common q raw (k:=0) (u:=[]) (v:=w) e (by simp)
  have g := congrFun (congrFun u 0) i
  simp only [eastern,if_pos (show -(↑(0:Nat):Int)≤i by omega),Ruler.origin] at g
  exact g.symm

theorem blank (C : Column) (n : Nat) (i : Int) (h : i< -(n:Int)) :
    fill q C n i=false := by
  induction n with
  | zero => rw [fill];dsimp only;rw [if_neg (by omega),if_neg (by omega)]
  | succ n ih =>
    rw [fill]
    dsimp only
    rw [if_neg (by omega)]
    exact ih (by omega)

theorem filled (w : Word) (n : Nat) :
    ∀ i≥ -(n:Int), fill q (column ((code q).row w)) n i=(code q).row w i := by
  induction n with
  | zero =>
    intro i h
    rw [fill]
    dsimp only
    by_cases b : 0<i
    · rw [if_pos b];exact (right q w i b).symm
    rw [if_neg b,if_pos (by omega),show i=0 by omega]
    rfl
  | succ n ih =>
    let x := (code q).row w
    let y := fill q (column x) n
    have g : ∀ i> -(↑(n+1:Nat):Int), x i=y i := fun i h => (ih i (by omega)).symm
    intro i hi
    rw [fill]
    dsimp only
    split
    · next b =>
      subst i
      have f := intercept (n+1) g
      have e : y (-↑(n+1:Nat))=false := blank q _ _ _ (by omega)
      rw [e,Bool.xor_false] at f
      exact f
    exact ih _ (by omega)

theorem depends {C D : Column} {n : Nat} (h : ∀ i≤n, C i=D i) :
    fill q C n=fill q D n := by
  induction n with
  | zero =>
    funext i
    rw [fill,fill,h _ (Nat.le_refl _)]
  | succ n ih =>
    rw [fill,fill,ih (fun i u => h i (by omega)),h _ (Nat.le_refl _)]

theorem restored (w : Word) : restore q (column ((code q).row w))=(code q).row w := by
  funext i
  exact filled q w _ i (by omega)

/-- A ray can be predicted for *any* date from its intercept prefix.
No input values outside ordinary site 0 enter this algorithm. -/
def predict (C : Column) (t : Nat) (r : Int) :=
  frame (fill q C (-r).toNat) t r

theorem ray (w : Word) (t : Nat) (r : Int) {C : Column}
    (h : ∀ i≤(-r).toNat, C i=column ((code q).row w) i) :
    predict q C t r=run ((code q).row w) t (r+↑t) := by
  rw [predict,depends q h]
  exact Ruler.same (filled q w _) t r (by omega)

theorem west (w : Word) (t d : Nat) {C : Column}
    (h : ∀ i≤d+2, C i=column ((code q).row w) i) :
    predict q C (t+(d+1)/2) (-2-↑d)=Siren.Wake.pulse (frame ((code q).row w) t) d := by
  rw [Siren.Wake.pulse,←Ruler.add]
  exact ray q w _ _ (fun i hi => h i (by omega))

variable (p : Target)

/-- Single fixed column interface for the full compiler. The table
is fixed. Echo's visit cursors and the growing prefixes live outside
the automaton. -/
def receiver (C : Column) :=
  let a := (Siren.target p).prog
  Siren.Wake.Alarm a.size (data a).length (restore a C)

theorem hears (w : Word) :
    Hit p w ↔ receiver p (column (Siren.input p w)) := by
  let a := (Siren.target p).prog
  have e : restore a (column (Siren.input p w))=Siren.input p w :=
    restored _ (Siren.encode w)
  rw [receiver]
  rw [e]
  exact Siren.Wake.alarm p w

theorem trains (w : Word) :
    let a := (Siren.target p).prog
    let C := column (Siren.input p w)
    Hit p w ↔ ∀ n, Siren.Wake.Sequence a.size (data a).length (restore a C) n := by
  let a := (Siren.target p).prog
  have e : restore a (column (Siren.input p w))=Siren.input p w :=
    restored _ (Siren.encode w)
  dsimp only
  rw [e]
  exact Siren.Wake.runs p w

end Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal
