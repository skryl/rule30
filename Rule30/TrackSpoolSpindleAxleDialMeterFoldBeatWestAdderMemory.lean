import Rule30.Pulse
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderCause

/-!
A finite adder in right-moving memory. The command pairs move west
through the register within one pass. The same operands and computed
results return as literal cells every 2^(12*width) ticks. No external
rewriting or second input stream is used. Each return performs the
same operation on the original operands.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
open Carrier (ray)
open Ruler (frame)
set_option maxRecDepth 5800
set_option maxHeartbeats 2700000

def compact (w : Word) : Row := fun i=>if i≤0 then Three.tape (compile w) i else false
def period (n : Nat) := 2^(12*n)
def date (n k : Nat) := period n*k
def pass (x : Row) (n k : Nat) := frame x (date n k)
def copy (x : Row) (k : Nat) : Nat → Word
  | 0 => []
  | n+1 => (!ray x k 0,!ray x (k+2) 0)::copy x (k+6) n

variable {x : Row} {t n k : Nat} {w v : Word} {c : Bool}

theorem on (w : Word) : Machine (compact w) 0 false w := by
  rw [Machine,show ray (compact w) 0=compact w by funext i;simp [ray,Rule30.run]]
  exact ⟨fun _ l=>if_pos l,if_neg (by decide),if_neg (by decide),
    if_neg (by decide),if_neg (by decide)⟩

theorem clear (w : Word) : Rule30.Pulse.Blank (compact w) 0 := fun _ l=>if_neg (by omega)

theorem exterior (w : Word) (i : Int) (l : i≤ -(↑(216*w.length:Nat):Int)) :
    compact w i=Three.wall i := by
  have z := (on w).left
  rw [show ray (compact w) 0=compact w by funext j;simp [ray,Rule30.run]] at z
  have p : Carrier.Agree 0 (ray (compact w) (compile w).length) Three.wall := by
    have a : ∀v:List Commands.Op,Carrier.Agree 0 (ray (Three.tape v) v.length) Three.wall := by
      intro v
      induction v with
      | nil =>
        intro j _
        simp [ray,Rule30.run,Three.tape]
      | cons q u ih =>
        have e : Carrier.Agree 0 (ray (Three.tape (q::u)) 1) (Three.tape u) :=
          fun j h=>Commands.advance_undo q _ j h
        rw [List.length_cons,show u.length+1=1+u.length by omega,Carrier.add]
        exact fun j h=>(e.after _ j h).trans (ih j h)
    exact fun j h=>(z.after _ j h).trans (a _ j h)
  rw [size] at p
  have f : Three.Tail (ray (compact w) (6*w.length)) 0 (0+6*w.length) := by
    intro j _
    rw [Three.edge,Three.fixed (by omega)]
    exact p _ (by omega)
  have e := Three.rewindTail f (-i).toNat (by omega)
  simp only [Three.edge,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,
    show -(↑(-i).toNat:Int)=i by omega] at e
  exact e

theorem Machine.inspect (h : Machine x t c w) : copy x t w.length=w := by
  induction w generalizing c t with
  | nil => rfl
  | cons p w ih =>
    rw [List.length_cons,copy,h.inputs.1,h.inputs.2,Bool.not_not,Bool.not_not,ih h.next]

theorem again (w : Word) (k : Nat) (i : Int) (l : -(↑(12*w.length:Nat):Int)≤i) :
    pass (compact w) w.length k i=compact w i := by
  induction k with
  | zero => simp [pass,date,Ruler.origin]
  | succ k ih =>
    have h := Rule30.Pulse.periodic (L:=0) (clear w) (date w.length k) (12*w.length) i l
    rw [pass,date,Nat.mul_succ]
    apply Eq.trans _ ih
    simpa only [Rule30.Pulse.delay,Nat.zero_add,period,pass,date,Rule30.Pulse.cell,frame] using h

theorem repeatCell (w : Word) (k t : Nat) (l : t≤6*w.length) (i : Int) (d : 0≤i) :
    ray (pass (compact w) w.length k) t i=ray (compact w) t i := by
  have q := Ruler.same (again w k) t (i-2*↑t) (by omega)
  simpa only [frame,ray,show i-2*↑t+↑t=i-↑t by omega] using q

theorem repeatRead (w : Word) (k t m : Nat) (l : t+6*m≤6*w.length) :
    read (pass (compact w) w.length k) t m=read (compact w) t m := by
  induction m generalizing t with
  | zero => rw [read,read,result,result,repeatCell w k t (by omega) _ (by decide)]
  | succ m ih =>
    rw [read,read,result,result,repeatCell w k _ (by omega) _ (by decide),ih _ (by omega)]

theorem repeatAdd (w : Word) (k : Nat) :
    read (pass (compact w) w.length k) 0 w.length=first w+second w := by
  rw [repeatRead _ _ _ _ (by omega),(on w).add]
  rfl

theorem repeatCopy (w : Word) (k : Nat) :
    copy (pass (compact w) w.length k) 0 w.length=w := by
  have a (m t : Nat) (l : t+6*m≤6*w.length) :
      copy (pass (compact w) w.length k) t m=copy (compact w) t m := by
    induction m generalizing t with
    | zero => rfl
    | succ m ih =>
      rw [copy,copy,repeatCell w k t (by omega) _ (by decide),
        repeatCell w k (t+2) (by omega) _ (by decide),ih _ (by omega)]
  rw [a _ _ (by omega)]
  exact (on w).inspect

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
