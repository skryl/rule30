import Rule30.ForwardCarry

/-!
Read four consecutive samples of a bit at one phase and four at
the phase P ticks later. If that bit complements after 2P, then a
pair (a,b) becomes (b,!a) after P. Find this same quarter turn in
at most three ticks. The test is insensitive to which of the four
phases starts the observation.
-/
namespace Rule30.ForwardQuarter
open RingScan

structure Four where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def Four.get (v : Four) : Nat → Bool
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | _ => v.d

def Four.not (v : Four) : Four := ⟨!v.a,!v.b,!v.c,!v.d⟩

def Four.change (v : Four) (i : Nat) := v.get i ^^ v.get (i+1)

def turn (v w : Four) (i j : Nat) :=
  v.get j == w.get i && w.get j != v.get i

def diff (v w : Four) (i : Nat) := v.change i != w.change i

def support (v w : Four) (i j k : Nat) :=
  diff v w i &&
    ((v.change i && (v.change j || v.change k)) ||
     (w.change i && (w.change j || w.change k)))

def eligible (v w : Four) := support v w 0 1 2 || support v w 2 0 1

structure Dates where
  load : Nat
  read : Nat
  finish : Nat
  deriving DecidableEq, Repr

def pick (v w : Four) : Dates :=
  if turn v w 0 1 then ⟨0,0,1⟩ else
  if turn v w 1 2 then ⟨1,1,2⟩ else
  if turn v w 2 3 then ⟨2,2,3⟩ else
  if turn v w 0 2 then ⟨0,if diff v w 1 then 1 else 0,2⟩ else
  if turn v w 1 3 then ⟨1,if diff v w 2 then 2 else 1,3⟩ else
  ⟨0,if diff v w 2 then 2 else 0,3⟩

/-- From the local control read to the end, the control masks are
opposite followed by the same suffix on each phase. That common
suffix is empty, 1 or 01. -/
def Tail (f : Nat → Bool) (i j : Nat) :=
  j=i+1 ∨ (j=i+2 ∧ f (i+1)=true) ∨
    (j=i+3 ∧ f (i+1)=false ∧ f (i+2)=true)

instance (f : Nat → Bool) (i j : Nat) : Decidable (Tail f i j) := by
  unfold Tail
  infer_instance

def Correct (v w : Four) (p : Dates) :=
  p.load≤p.read ∧ p.read<p.finish ∧ p.finish≤3 ∧
  v.get p.finish=w.get p.load ∧ w.get p.finish=(!v.get p.load) ∧
  v.change p.read≠w.change p.read ∧
  Tail v.change p.read p.finish ∧ Tail w.change p.read p.finish

instance (v w : Four) (p : Dates) : Decidable (Correct v w p) := by
  unfold Correct
  infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem selected (v w : Four) (h : eligible v w=true) : Correct v w (pick v w) := by
  have a : ∀ a b c d e f g h : Bool,
      let z : Four := ⟨a,b,c,d⟩
      let y : Four := ⟨e,f,g,h⟩
      eligible z y=true → Correct z y (pick z y) := by decide +kernel
  exact a v.a v.b v.c v.d w.a w.b w.c w.d h

theorem invariant (v w : Four) :
    pick w v.not=pick v w ∧ support w v.not 0 1 2=support v w 0 1 2 := by
  have a : ∀ a b c d e f g h : Bool,
      let z : Four := ⟨a,b,c,d⟩
      let y : Four := ⟨e,f,g,h⟩
      pick y z.not=pick z y ∧ support y z.not 0 1 2=support z y 0 1 2 := by decide +kernel
  exact a v.a v.b v.c v.d w.a w.b w.c w.d

end Rule30.ForwardQuarter
