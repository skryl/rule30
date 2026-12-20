import Rule30.LampStopBorrowToggleContactOctetFieldRollRun

/-!
One NOR controls a bit at every return. The current value of that
bit decides whether an active register increments or decrements.
When inactive the register adds two. A third site toggles every
second return exactly on equal input bits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8500

def Data.run (p : Data) : Nat → Data
  | 0 => p
  | k+1 => (p.run k).next

def value (v : Row) := (v (-1)).toNat+2*(v (-2)).toNat
def motion (a b : Bool) (n : Nat) :=
  (n+(if a then (if b then 1 else 3) else 2))%4
def phase (w : Row) (b x y : Bool) (k : Nat) := frame (board w b true x y) (time k)

def Data.amount (p : Data) := p.l.toNat+2*p.h.toNat
def Data.flip (p : Data) := { p with b:= !p.b }
def Data.mark (p : Data) := { p with h:= !p.h }

theorem Data.moved (p : Data) :
    p.next.amount=motion p.gate p.b p.amount := by
  cases p with
  | mk x y b l h z => revert x y b l h z; decide +kernel

theorem Data.twice (p : Data) :
    p.next.next=p.swap (p.x == p.y) := by
  cases p with
  | mk x y b l h z => revert x y b l h z; decide +kernel

theorem Data.inputs (p : Data) (k : Nat) :
    (p.run k).x=p.x ∧ (p.run k).y=p.y := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ih

variable {v : Row} {p : Data} {b x y : Bool} {w : Row}

theorem Fits.read (h : Fits v p) :
    v 3=p.gate ∧ v 0=p.b ∧ v (-1)=p.l ∧ v (-2)=p.h ∧
      v (-3)=p.z ∧ value v=p.amount := by
  refine ⟨h.line 6 (by decide),h.line 3 (by decide),h.line 2 (by decide),
    h.line 1 (by decide),h.line 0 (by decide),?_⟩
  have a : v (-1)=p.l := h.line 2 (by decide)
  have e : v (-2)=p.h := h.line 1 (by decide)
  rw [value,a,e,Data.amount]

theorem Fits.repeat (h : Fits v p) (k : Nat) :
    Fits (frame v (cycle*k)) (p.run k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact ih.next

theorem atPhase (w : Row) (b x y : Bool) (k : Nat) :
    Fits (phase w b x y k) ((load w b x y).run k) := by
  rw [phase,time,Ruler.add]
  exact (initial w b x y).repeat k

theorem following (w : Row) (b x y : Bool) (k : Nat) :
    phase w b x y (k+1)=frame (phase w b x y k) cycle := by
  rw [phase,phase,time,time,Nat.mul_succ,←Nat.add_assoc,Ruler.add]

theorem live (w : Row) (b x y : Bool) (k : Nat) :
    let f := phase w b x y
    f k 3= !(x || y) ∧ f (k+1) 0=(f k 0 ^^ f k 3) ∧
      value (f (k+1))=motion (f k 3) (f k 0) (value (f k)) ∧
      value (f (k+2))=value (f k) ∧
      f (k+2) (-3)=(f k (-3) ^^ (x == y)) := by
  let p := (load w b x y).run k
  have i : Fits (phase w b x y k) p := atPhase _ _ _ _ _
  have a : p.x=x := ((load w b x y).inputs k).1
  have e : p.y=y := ((load w b x y).inputs k).2
  have r := i.next.next
  rw [Data.twice] at r
  dsimp only
  rw [show k+2=k+1+1 by rfl,following w b x y (k+1),following w b x y k,
    i.read.1,i.read.2.1,i.read.2.2.2.2.1,i.read.2.2.2.2.2,i.next.read.2.1,
    i.next.read.2.2.2.2.2,r.read.2.2.2.2.1,r.read.2.2.2.2.2,Data.moved]
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · rw [Data.gate,a,e]
  rw [Data.swap,a,e]

private theorem edited : ∀x y b l h z : Bool,∀i : Fin 12,
    let p : Data := ⟨x,y,b,l,h,z⟩
    p.flip.bits.testBit i.val=(p.bits.testBit i.val ^^ decide (i.val=3)) ∧
    p.mark.bits.testBit i.val=(p.bits.testBit i.val ^^ decide (i.val=1)) := by
  decide +kernel

theorem Fits.edit (h : Fits v p) :
    Fits (change v 0 true) p.flip ∧ Fits (change v (-2) true) p.mark := by
  have e (i) (l : i<9) : Ready (change v i true) := by
    intro j g
    rw [change,if_pos rfl,HiddenTile.Relay.put,if_neg (by omega),h.1 _ g]
  refine ⟨⟨e _ (by decide),?_⟩,⟨e _ (by decide),?_⟩⟩
  · intro i l
    have g := (edited p.x p.y p.b p.l p.h p.z ⟨i,l⟩).1
    change p.flip.bits.testBit i=(p.bits.testBit i ^^ decide (i=3)) at g
    rw [g,h.2 _ l]
    by_cases a : i=3
    · subst i;simp [change,HiddenTile.Relay.put]
    simp [change,HiddenTile.Relay.put,a,show -3+↑i≠(0:Int) by omega]
  intro i l
  have g := (edited p.x p.y p.b p.l p.h p.z ⟨i,l⟩).2
  change p.mark.bits.testBit i=(p.bits.testBit i ^^ decide (i=1)) at g
  rw [g,h.2 _ l]
  by_cases a : i=1
  · subst i;simp [change,HiddenTile.Relay.put]
  simp [change,HiddenTile.Relay.put,a,show -3+↑i≠(-2:Int) by omega]

theorem Fits.cause (h : Fits v p) (a : p.gate=true) :
    let n := frame v cycle
    let m := frame (change v 0 true) cycle
    m (-2)= !n (-2) ∧ m (-1)=n (-1) ∧
      frame (change n (-2) true) cycle (-3)= !frame n cycle (-3) := by
  dsimp only
  rw [h.edit.1.next.read.2.2.2.1,h.next.read.2.2.2.1,h.edit.1.next.read.2.2.1,
    h.next.read.2.2.1,h.next.edit.2.next.read.2.2.2.2.1,h.next.next.read.2.2.2.2.1]
  exact (by decide +kernel : ∀x y b l h z : Bool,let q : Data := ⟨x,y,b,l,h,z⟩
    q.gate=true → q.flip.next.h= !q.next.h ∧ q.flip.next.l=q.next.l ∧
      q.next.mark.next.z= !q.next.next.z) p.x p.y p.b p.l p.h p.z a

theorem causal (w : Row) (b : Bool) (k : Nat) :
    let v := phase w b false false k
    let n := phase w b false false (k+1)
    let m := frame (change v 0 true) cycle
    m (-2)= !n (-2) ∧ m (-1)=n (-1) ∧
      frame (change n (-2) true) cycle (-3)= !phase w b false false (k+2) (-3) := by
  have h := atPhase w b false false k
  dsimp only
  rw [following w b false false (k+1),following w b false false k]
  apply h.cause
  rw [←h.read.1,(live w b false false k).1]
  rfl

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
