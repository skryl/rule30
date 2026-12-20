import Rule30.TrackSpoolCross

/-!
Twelve predecessor rows implement a two-state machine across arbitrarily
wide lanes. One literal b per lane, a common ten-cell separator, and
the unmodified period-five stock suffice. The incoming state p changes
if and only if b is low. Three disjoint physical marks distinguish
the productive outputs of the first pass after the singleton boundary.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open RingScan.Carry
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 6000

def input (b : Bool) : Word := [true,true,b,false,false]
def stock := input true ++ input true
def sep : Word := [false,false,false,true,true,true,true,true,true,false]
def fill (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ fill w n

def pre := sep ++ fill stock 3
def post (b : Bool) := input b ++ fill stock 3
def lane (r : Nat) (b : Bool) :=
  pre ++ (fill stock r ++ (post b ++ fill stock r))
def jump (r : Nat) := 40+10*r
def pitch (r : Nat) := 75+20*r
def next (p b : Bool) := if b then p else !p

def east : Column := [hot,hot,warm,hot,cold,hot,hot,warm,hot,cold,hot,hot]
def arrive : Bool → Column
  | true => [hot,cold,hot,cold,hot,cold,hot,cold,hot,warm,hot,warm]
  | false => [cold,hot,warm,hot,hot,hot,warm,hot,cold,hot,cold,hot]
def leave : Bool → Bool → Column
  | false,false => [hot,hot,warm,cold,hot,hot,warm,cold,hot,hot,warm,hot]
  | false,true => [cold,hot,warm,hot,hot,warm,hot,cold,hot,cold,hot,warm]
  | true,false => [cold,hot,warm,hot,hot,hot,warm,hot,cold,hot,cold,hot]
  | true,true => [hot,cold,hot,cold,hot,cold,cold,hot,cold,hot,warm,hot]

def Valid (q : Column) (p : Bool) := (q=east ∧ p=true) ∨
    ∃a b,q=leave a b ∧ p=next a b

def bright (p b : Bool) := p && b
def muted (p b : Bool) := !p && b
def small (p b : Bool) := !p && !b

def display (p b : Bool) : Word :=
  [small p b,false,!(p && !b),true,muted p b,bright p b,bright p b,
    !(muted p b),!(next p b),!(muted p b)]

theorem preamble {q : Column} {p : Bool} (h : Valid q p) :
    (cross q pre).1=arrive p := by
  rcases h with ⟨rfl,rfl⟩|⟨a,b,rfl,rfl⟩
  · decide +kernel
  cases a <;> cases b <;> decide +kernel

theorem wait (p : Bool) : (cross (arrive p) stock).1=arrive p := by
  cases p <;> decide +kernel

theorem select (p b : Bool) : (cross (arrive p) (post b)).1=leave p b ∧
    (cross (arrive p) (post b)).2[2]?=some (next p b) ∧
    (cross (arrive p) (post b)).2[0]?=some p := by
  cases p <;> cases b <;> decide +kernel

theorem cycle (p b : Bool) : cross (leave p b) stock=(leave p b,display p b) := by
  cases p <;> cases b <;> decide +kernel

theorem size (w : Word) (n : Nat) : (fill w n).length=w.length*n := by
  induction n with
  | zero => simp [fill]
  | succ n ih => rw [fill,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem space (r : Nat) (b : Bool) : (lane r b).length=pitch r := by
  simp only [lane,List.length_append,size,show pre.length=40 from rfl,
    show stock.length=10 from rfl,show (post b).length=35 from rfl,pitch]
  omega

theorem fixed (q : Column) (r : Nat) (h : (cross q stock).1=q) :
    cross q (fill stock r)=(q,fill (cross q stock).2 r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [fill,join,h,ih];rfl

def front (q : Column) (p : Bool) (r : Nat) :=
  (cross q pre).2 ++ fill (cross (arrive p) stock).2 r
def localWord (p b : Bool) := (cross (arrive p) (post b)).2

theorem bounds (q : Column) (p b : Bool) (r : Nat) :
    (front q p r).length=jump r ∧ (localWord p b).length=35 := by
  rw [front,List.length_append,width,size,width,localWord,width]
  exact ⟨rfl,rfl⟩

theorem process {q : Column} {p : Bool} (h : Valid q p) (r : Nat) (b : Bool) :
    cross q (lane r b)=(leave p b,front q p r ++
      (localWord p b ++ fill (display p b) r)) := by
  have e := cycle p b
  have f : (cross (leave p b) stock).1=leave p b := by rw [e]
  rw [lane,join,preamble h,join,fixed _ _ (wait p)]
  dsimp only
  rw [join,(select p b).1,fixed _ _ f,e]
  simp only [front,localWord,List.append_assoc]

end Rule30.TrackSpool.Cross
