import Rule30.CopperDartDiagnostic

/-! Two calendars for the Fuse inputs. A constant stride gives two potential
dates. The second calendar uses two strides and a single common command date. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
def edge (k : Nat) := Flag.ref.tap (k+1)

theorem below (k : Nat) : edge k<12 := by
  have h := Flag.priorCrown k
  change edge k-↑(Flag.offset k)<12-↑(Flag.offset k) at h;omega

def sample (k : Nat) : Ray where
  x := Copper.place Flag.anchor (edge k)
  period := 128*2^(k+1)
  flip := by
    have f : Rightmost (frame Flag.anchor (128*2^(k+1))) Flag.anchor (edge k) :=
      Flag.ref.change _
    constructor
    · rw [frame,Copper.translate,Copper.place,Int.zero_add,Int.add_zero]
      exact f.1
    intro i l
    rw [frame,Copper.translate,Copper.place,←Int.add_assoc]
    exact f.2 _ (by omega)

def factor (sync : Bool) (n : Nat) (b : Bool) :=
  if sync then epoch n (!b) else 1
def stride (sync : Bool) (n : Nat) (b : Bool) := 128*(5*factor sync n b)
def tick (sync : Bool) (n : Nat) (b : Bool) := stride sync n b*epoch n b
def time (sync : Bool) (n : Nat) (a b : Bool) (i : Nat) := stride sync n b*strobe n a b i
def limit (n : Nat) := age (stop n+184) []
def links (sync : Bool) (n : Nat) := tick sync n false+tick sync n true+
    2*(sample (count n)).period + (stride sync n false+stride sync n true)*limit n + 1

variable (sync : Bool) (n : Nat) (a b : Bool)

theorem odd : (5*factor sync n b)%2=1 := by
  rw [factor];split
  · have := Fuse.odd n (!b);omega
  decide

theorem minimum : 640≤stride sync n b := by
  have := odd sync n b
  unfold stride
  omega

theorem enough : tick sync n b+2*(sample (count n)).period<links sync n := by
  unfold links;cases b <;> omega

theorem single : stride false n b=640 := rfl

theorem together : tick true n b=640*Fuse.product n := by
  rw [tick,stride,factor,if_pos rfl,Nat.mul_assoc,Nat.mul_assoc,Fuse.both]
  omega

theorem launched : time sync n a b (count n)=tick sync n b := by
  rw [time,tick,Fuse.common]

def layout : Socket where
  c := sample (count n)
  bound := 29-edge (count n)
  stop i h := Flag.quietEast _ (by change 29<edge (count n)+i;omega)
  pos := by have := below (count n);omega
  time := tick sync n b
  links := links sync n
  safe := enough sync n b

def seed := (layout sync n b).seed a b
def date := (layout sync n b).alarm a
def address := (layout sync n b).upper a
def second := (layout sync n b).lower a
def header := address sync n a b+12-edge (count n)-↑(tick sync n b)

end Rule30.Copper.Dart
