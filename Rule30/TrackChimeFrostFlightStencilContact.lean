import Rule30.TrackChimeFrostFlightStencilRay

/-! A two-tick test and a three-cell test at one tick.
The pair at a diagonal contact is 00 on one, 11 on zero,
and changes on empty. No marker, carry or depth comparison
is part of either literal test. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def before (x : Row) (i n : Nat) := run x (date i n) (site i n)
def after (x : Row) (i n : Nat) := run x (date i n+1) (site i n+1)
def gate (x : Row) (i n : Nat) :=
  run x (date i n) (site i n+1) || run x (date i n) (site i n+2)

def pattern (x : Row) (t : Nat) (a : Int) :=
  (run x t a,run x t (a+1),run x t (a+2))

def decode (p : Bool × Bool × Bool) : Option Bool :=
  if p.2.1 || p.2.2 then none else some (!p.1)

def reading (x : Row) (i n : Nat) := decode (pattern x (date i n) (site i n))

theorem xorGate (x : Row) (i n : Nat) :
    after x i n=(before x i n ^^ gate x i n) := by
  rw [after,before,gate,run,Rule30.step,Int.add_sub_cancel,
    show site i n+1+1=site i n+2 by omega,localRule]

theorem diagonal (x : Row) (i n : Nat) :
    reading x i n=if before x i n=after x i n then some (!before x i n) else none := by
  change (if gate x i n then none else some (!before x i n))=_
  rw [xorGate]
  cases gate x i n <;> cases before x i n <;> rfl

theorem contact (w : Word) (i n : Nat) :
    before (seed w) i n=trace i (delay i+(age w+n)) ∧
    after (seed w) i n=trace i (delay i+1+(age w+n)) := by
  rw [before,after,seed,shift,shift,trace,trace,Ruler.frame,Ruler.frame]
  unfold date site
  unfold date
  constructor <;> congr 1 <;> omega

theorem literal (x : Row) (i n : Nat) (b : Bool) :
    pattern x (date i n) (site i n)=(b,false,false) ↔
      before x i n=b ∧ after x i n=b := by
  rw [xorGate,pattern,gate,before]
  generalize run x (date i n) (site i n)=p
  generalize run x (date i n) (site i n+1)=q
  generalize run x (date i n) (site i n+2)=r
  cases b <;> cases p <;> cases q <;> cases r <;> decide

theorem fixed (x : Row) (i n : Nat) :
    reading x i n=none ↔ gate x i n=true := by
  change (if gate x i n then none else some (!before x i n))=none ↔ _
  cases gate x i n <;> simp

end Rule30.TrackChime.Frost.Flight.Stencil
