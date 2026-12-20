import Rule30.LampStopBorrowToggleContactOctetChainLive
import Rule30.Locality

/-!
Every pair farther west is another two-bit register with the same
eight possible operations. Its instruction depends only on a finite
strip of generated eastern data. It can be followed by arbitrarily
many further registers. This structural result does not assert that
arbitrary instruction streams can be chosen independently.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Cascade
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6800

def word (l h : Bool) : Acc := ⟨(l.toNat+2*h.toNat)%4,by omega⟩
def held (x : Row) (j : Int) := word (x (j-1)) (x (j-2))
def select (a b : Bool) : Route := if a then 7 else if b then 1 else 4

def compose (f g : Route) : Route :=
  let u := apply f ⟨g.val%4,by omega⟩
  ⟨(u.val+4*(decide (4≤f.val) ^^ decide (4≤g.val)).toNat)%8,by omega⟩

def program (x : Row) (j : Int) : Nat → Route
  | 0 => 0
  | t+1 => compose (select (frame x t j) (frame x t (j+1))) (program x j t)

theorem action : ∀l h a b : Bool,
    word (l ^^ (a || b)) (h ^^ (l || a))=apply (select a b) (word l h) := by
  decide +kernel

theorem composed : ∀f g : Route,∀s : Acc,apply (compose f g) s=apply f (apply g s) := by
  decide +kernel

theorem faithful : ∀f g : Route,(∀s : Acc,apply f s=apply g s) → f=g := by
  decide +kernel

theorem permutes : ∀f : Route,∀a b : Acc, apply f a=apply f b ↔ a=b := by
  decide +kernel

theorem physical (x : Row) (j : Int) (t : Nat) :
    held (frame x t) j=apply (program x j t) (held x j) := by
  induction t with
  | zero =>
    rw [Ruler.origin,program]
    exact (by decide +kernel : ∀a : Acc,a=apply 0 a) _
  | succ t ih =>
    rw [program,composed,←ih,held,held,HiddenTile.advance,HiddenTile.advance,
      show j-1+1=j by omega,show j-1+2=j+1 by omega,
      show j-2+1=j-1 by omega,show j-2+2=j by omega,localRule,localRule,action]

variable {x y : Row} {j : Int} {n : Nat}

theorem finite (e : ∀r,j≤r → r<j+2*↑n → x r=y r) : program x j n=program y j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (r : Int) (a : j≤r) (b : r≤j+1) : frame x n r=frame y n r := by
      apply light_cone
      intro k l u
      exact e k (by omega) (by omega)
    rw [program,program,h j (by omega) (by omega),h (j+1) (by omega) (by omega),
      ih (fun r g l=>e r g (by omega))]

theorem retain (e : ∀r,j≤r → x r=y r) (n : Nat) :
    held (frame x n) j=held (frame y n) j ↔ held x j=held y j := by
  rw [physical,physical,finite (n:=n) (fun r l _=>e r l),permutes]

def cut (i : Nat) : Int := 4-2*↑i
def plane (x : Row) (start k : Nat) := frame x (start+12288*k)
def data (x : Row) (start k i : Nat) := held (plane x start k) (cut i)
def op (x : Row) (start k i : Nat) := program (plane x start k) (cut i) 12288

theorem cascade (x : Row) (start k i : Nat) :
    data x start (k+1) i=apply (op x start k i) (data x start k i) := by
  unfold data op plane
  rw [Nat.mul_succ,←Nat.add_assoc,Ruler.add x (start+12288*k),physical]

theorem localProgram (start k i : Nat)
    (e : ∀r,cut i≤r → r<cut i+24576 → plane x start k r=plane y start k r) :
    op x start k i=op y start k i := by
  exact finite (fun r l u=>e r l (by omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Cascade
