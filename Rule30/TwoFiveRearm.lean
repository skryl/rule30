import Rule30.TwoFiveRearmLoad
import Rule30.TwoFiveGuardedPeriodic

/-!
A geometric marker selected by actual arithmetic can start another
countdown. Repeat indefinitely on one ultimately periodic input.
Only the one guarded bit is carried between operations. The input
magnitudes and countdown lengths in the lower tape are prescribed.
-/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor.Front (shift)
open Routing.Op (LeftEq)
open Ruler (frame)

def Command.tile (d : Command) : Guarded.Tile where
  ticks := d.ticks
  cells := d.cells
  pos := by unfold cells;omega
  act := d.apply
  make := Rearm.tile d
  Observed x := Step (align x d) d
  preserve := Rearm.tile.preserve _
  send := by
    intro x y a g
    have h := Rearm.tile.send a g
    rw [shift_next] at h
    exact h

def compile (ds : List Command) := Guarded.compile (ds.map Command.tile)
def Valid (x : Row) (ds : List Command) := Guarded.Valid x (ds.map Command.tile)

theorem go {x target : Row} (ds : List Command) (a : LeftEq x (compile ds target))
    (g : x 1=true) :
    let p := ds.map Command.tile
    let y := Guarded.after x (Guarded.ticks p) (Guarded.cells p)
    Valid x ds ∧ LeftEq y target ∧ y 0=Guarded.compute p (x 0) ∧ y 1=true :=
  Guarded.go _ a g

def loop (n k : Nat) : Command := ⟨n,k,0,Nat.pow_pos (by decide)⟩
def start (n k : Nat) := Guarded.constant (loop n k).tile
def elapsedAt (d : Command) (i : Nat) := d.ticks*i
def rayAt (d : Command) (i : Nat) : Int := -(↑(d.cells*i:Nat):Int)

def checkpoint (x : Row) (d : Command) (i : Nat) :=
  shift (frame x (elapsedAt d i)) (rayAt d i)

theorem checkpoint.actual (x : Row) (d : Command) (i : Nat) (j : Int) :
    checkpoint x d i j=run x (d.ticks*i) (j+↑(d.ticks*i:Nat)-↑(d.cells*i:Nat)) := by
  rw [checkpoint,elapsedAt,rayAt,shift,frame]
  congr 1
  omega

private theorem count (d : Command) (i : Nat) :
    Guarded.time (fun _ => d.tile) i=d.ticks*i ∧
      Guarded.width (fun _ => d.tile) i=d.cells*i := by
  induction i with
  | zero => simp [Guarded.time,Guarded.width]
  | succ i ih =>
    rw [Guarded.time,Guarded.width,ih.1,ih.2,Nat.mul_succ,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem live (d : Command) (q : Bool) (i : Nat) :
    let x := Guarded.constant d.tile q
    let y := checkpoint x d i
    Step (align y d) d ∧ y 1=true ∧
      checkpoint x d (i+1) 0=d.apply (y 0) ∧
      port (align y d) d=checkpoint x d (i+1) 0 := by
  let p : Guarded.Stream := fun _ => d.tile
  let x := Guarded.constant d.tile q
  have eq (j : Nat) : Guarded.stage p x j=checkpoint x d j := by
    unfold Guarded.stage Guarded.after p
    rw [(count d j).1,(count d j).2]
    rfl
  have h := Guarded.execute p q i
  have g := Guarded.execute p q (i+1)
  change Step (align (checkpoint x d i) d) d ∧ _
  have s : Step (align (Guarded.stage p x i) d) d := h.2.2.2
  rw [eq] at s
  have signal : checkpoint x d (i+1) 0=d.apply (checkpoint x d i 0) := by
    rw [←eq,←eq,show x=Guarded.seed p q by rfl,g.2.1,h.2.1,Guarded.value]
    rfl
  refine ⟨s,?_,signal,?_⟩
  · rw [←eq];exact h.2.2.1
  change port (align (checkpoint x d i) d) d=checkpoint x d (i+1) 0
  rw [signal,s.borrow,align,shift,show pin d.count+ -pin d.count=0 by omega]

theorem periodic (n k : Nat) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^Guarded.span (loop n k).tile ∧
      ∀ q j, j< -((loop n k).cells:Int)-a → start n k q (j-r)=start n k q j :=
  Guarded.bounded _

theorem single (n k : Nat) (j : Int) :
    start n k false j≠start n k true j ↔ j=0 := Guarded.single _ _

theorem right (n k : Nat) (q : Bool) (j : Int) (hj : 1<j) : start n k q j=false := by
  rw [start,Guarded.constant,Guarded.seed,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem forever (n k : Nat) (q : Bool) (i : Nat) :
    let d := loop n k
    let x := start n k q
    let y := checkpoint x d i
    let z := checkpoint x d (i+1)
    Step (align y d) d ∧ y 1=true ∧ z 0=(!y 0) ∧ port (align y d) d=z 0 := by
  obtain ⟨s,g,v,h⟩ := live (loop n k) q i
  rw [Command.apply,show (loop n k).a=0 by rfl,decide_eq_true rfl,Bool.and_true] at v
  exact ⟨s,g,v,h⟩

end Rule30.Two.Feedback.Five.Rearm
