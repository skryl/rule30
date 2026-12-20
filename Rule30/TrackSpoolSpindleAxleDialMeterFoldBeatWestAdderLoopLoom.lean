import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopCause

/-!
An infinite continuation for the same two-ray pulse compiler.
A nonempty block determines an additional initial segment irrespective
of the pending commands. This gives the pulse stream for indefinitely
repeating that block without an externally supplied repetition count.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Commands (Op)
set_option maxRecDepth 6000
set_option maxHeartbeats 2300000

abbrev Stream := Nat → Op
def D (p : Stream) : Stream := fun t=>controller (p t) (p (t+1))
def lower : Nat → Stream → Stream
  | 0,p => p
  | n+1,p => D (lower n p)
def skip (n : Nat) (p : Stream) : Stream := fun t=>p (n+t)
def cat : List Op → Stream → Stream
  | [],p => p
  | a::w,p => fun i=>match i with | 0 => a | k+1 => cat w p k
def rails (a : Instruction) (p : Stream) :=
  cat (selectRail (polarity a.data a.invert)) (D (cat (zero::short a.data) p))
def emit (a : Instruction) (p : Stream) := lower 2 (rails a p)
def block : Code → Stream → Stream
  | [],p => p
  | a::s,p => emit a (block s p)
def Same (n : Nat) (p q : Stream) := ∀i,i<n → p i=q i

variable {p q : Stream} {n m : Nat} {a : Instruction} {s : Code}

theorem lower_add (n m : Nat) (p : Stream) :
    lower (n+m) p=lower m (lower n p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,lower,lower,ih]

theorem skip_add (n m : Nat) (p : Stream) :
    skip (n+m) p=skip m (skip n p) := by
  funext i
  simp only [skip,Nat.add_assoc]

theorem skip_D (n : Nat) (p : Stream) : skip n (D p)=D (skip n p) := rfl

theorem skip_lower (n m : Nat) (p : Stream) :
    skip n (lower m p)=lower m (skip n p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lower,lower,skip_D,ih]

theorem skip_cat (l : List Op) (p : Stream) : skip l.length (cat l p)=p := by
  induction l with
  | nil => funext i; simp [skip,cat]
  | cons a l ih =>
    funext i
    rw [skip,List.length_cons,Nat.succ_add,cat]
    exact congrFun ih i

theorem Same.cat (e : Same n p q) (l : List Op) :
    Same (l.length+n) (Loom.cat l p) (Loom.cat l q) := by
  induction l with
  | nil => simpa [Loom.cat] using e
  | cons a l ih =>
    intro i j
    cases i with
    | zero => rfl
    | succ i => exact ih _ (by simp only [List.length_cons] at j;omega)

theorem Same.lower (e : Same n p q) (g : m+k≤n) :
    Same m (Loom.lower k p) (Loom.lower k q) := by
  induction k generalizing m with
  | zero => exact fun i h=>e i (by omega)
  | succ k ih =>
    have r := ih (m:=m+1) (by omega)
    intro i h
    rw [Loom.lower,Loom.lower,D,D,r i (by omega),r (i+1) (by omega)]

theorem skip_emit (a : Instruction) (p : Stream) :
    skip a.cost (emit a p)=lower 3 p := by
  have l : (selectRail (polarity a.data a.invert)).length=8 := by
    cases polarity a.data a.invert <;> rfl
  have z : a.cost=(selectRail (polarity a.data a.invert)).length+(zero::short a.data).length := by
    rw [Instruction.cost,l,List.length_cons,shortLength];omega
  rw [z,emit,rails,skip_lower,skip_add,skip_cat,skip_D,skip_cat]
  rfl

theorem skip_block (s : Code) (p : Stream) :
    skip (ticks s) (block s p)=lower (3*s.length) p := by
  induction s with
  | nil => funext i;simp [block,ticks,skip,lower]
  | cons a s ih =>
    rw [ticks,block,skip_add,skip_emit,skip_lower,ih,List.length_cons,
      show 3*(s.length+1)=3*s.length+3 by omega,lower_add]

theorem Same.emit (e : Same n p q) (a : Instruction) :
    Same (n+1) (Loom.emit a p) (Loom.emit a q) := by
  have f := (e.cat (zero::short a.data)).lower (m:=n) (k:=1) (by
    rw [List.length_cons];omega)
  have l : (selectRail (polarity a.data a.invert)).length=8 := by
    cases polarity a.data a.invert <;> rfl
  exact (f.cat (selectRail (polarity a.data a.invert))).lower (k:=2) (by rw [l];omega)

theorem Same.block (e : Same n p q) (s : Code) :
    Same (n+s.length) (Loom.block s p) (Loom.block s q) := by
  induction s with
  | nil => exact e
  | cons a s ih => exact ih.emit a

def tower (s : Code) : Nat → Stream
  | 0 => fun _=>zero
  | n+1 => block s (tower s n)
def loop (s : Code) : Stream := fun i=>tower s (i+1) i

theorem stable (z : s≠[]) (h : n≤m) : Same n (tower s n) (tower s m) := by
  have l : 0<s.length := List.length_pos_iff.mpr z
  induction n generalizing m with
  | zero => intro i g;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have a := (ih (m:=m) (by omega)).block s
      exact fun i g=>a i (by omega)

theorem fixed (z : s≠[]) : block s (loop s)=loop s := by
  funext i
  have a : Same i (tower s i) (loop s) := by
    intro k e
    exact (stable z (n:=k+1) (m:=i) e _ (by omega)).symm
  exact (a.block s i (by have := List.length_pos_iff.mpr z;omega)).symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
