import Rule30.DoubleTapePentRadixShiftVisit
import Rule30.DoubleTapePentRadixTripleCarry

/-! A productive turn and one ordinary deletion. Both writes in
the pending positions pass into the next productive turn as its
head and its occupancy flag. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Pair (bits digits)
open Hub (first second)

def base (a : Data) := bits a.1 a.2 false
def start (a : Data) := Queue.tape (base a)
def out (a d : Data) := store a.1 a.2 d.1 d.2
def roll (a d : Data) : Data := (middle a.1 a.2 d.1 d.2,right a.1 a.2 d.2)

structure Schedule where
  data : Nat → Data

namespace Schedule

def operations (p : Schedule) : Station.Program := fun n =>
  if n%2=0 then block (p.data (n/2)) else Triple.control Tag.pop
def current (p : Schedule) (a : Data) : Nat → Data
  | 0 => a
  | m+1 => roll (p.current a m) (p.data m)
def packet (p : Schedule) (a : Data) (k : Nat) :=
  state (Station.maps p.operations) 0 (base a) k
def Repeats (p : Schedule) (d : Nat) := 0<d ∧ ∀m,p.data (m+d)=p.data m

variable (p : Schedule)

theorem periodic {d : Nat} (a : p.Repeats d) : Station.Repeats p.operations 0 (2*d) := by
  refine ⟨Nat.mul_pos (by decide) a.1,fun k _ => ?_⟩
  rw [operations,operations,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),a.2]

theorem issue (m : Nat) : p.operations (2*m)=block (p.data m) := by
  rw [operations,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]

theorem pop (m : Nat) : p.operations (2*m+1)=Triple.control Tag.pop := if_neg (by omega)

theorem succ (a : Data) (k : Nat) :
    p.packet a (k+1)=(p.operations k).next (p.packet a k) := by
  rw [packet,state,Nat.zero_add]
  rfl

theorem firstStep (d a : Data) : (block d).next (base a)=out a d := by
  change write d (base a)=_
  rw [write,base,(digits _ _ _).1,(digits _ _ _).2.1]
  rfl

theorem secondStep (d a : Data) : (Triple.control Tag.pop).next (out a d)=base (roll a d) := by
  change advance Tag.pop (bits _ _ _)=_
  rw [Tag.erase]
  rfl

theorem begin (a : Data) (m : Nat) : p.packet a (2*m)=base (p.current a m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,succ,succ,ih,issue,pop,firstStep,secondStep,current]

theorem written (a : Data) (m : Nat) :
    p.packet a (2*m+1)=out (p.current a m) (p.data m) := by
  rw [succ,begin,issue,firstStep]

end Schedule

def Installed (x : Row) (p : Schedule) (a : Data) := Station.Ready x p.operations 0 (base a)

theorem installation {p : Schedule} {d : Nat} (h : p.Repeats d) :
    ∃e : Encoding,∀a,Installed (e.row (start a)) p a := by
  obtain ⟨e,s⟩ := Station.periodic (p.periodic h)
  refine ⟨e,fun a => ?_⟩
  have z := s (start a)
  rwa [start,Queue.tape.round] at z

variable {p : Schedule} {a : Data} {x : Row}

theorem Installed.after (s : Installed x p a) (k : Nat) :
    Station.Ready (orbit x k) p.operations k (p.packet a k) := by
  have h := Station.Ready.after s k
  rwa [Nat.zero_add] at h

theorem Installed.visit (s : Installed x p a) (m : Nat) :
    Visit (orbit x (2*m)) (base (p.current a m)) (p.data m)
      (Station.deck p.operations (2*m+1)) := by
  have h := (s.after (2*m)).round
  rw [p.begin,p.issue] at h
  exact h

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
