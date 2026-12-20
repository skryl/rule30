import Rule30.TrackSpoolQuotientFieldWindowOrbit

/-!
Shift a pulse history one place to inspect the two rays west of
the current data cell. Discard the inserted western bit. Every
original bit remains exact at its translated coordinate.
-/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open Window
open Plan.Packed (update)

def shifted (u : Path) : Path := ⟨u.width+1,u.word <<< 1,u.proof⟩

def tracks (x y : Path) :=
  x.width≤y.width+1 ∧ x.proof=y.proof ∧
  ∀i : Nat,x.word.testBit (i+1)=y.word.testBit i

theorem tracks_next {x y : Path} (h : tracks x y) : tracks x.next y.next := by
  obtain ⟨l,e,b⟩ := h
  simp only [tracks,Path.next,e]
  refine ⟨by omega,trivial,?_⟩
  intro i
  rw [update,update,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    ←Nat.add_assoc,←Nat.add_assoc,b,b,b]

theorem shadow (u : Path) (t : Nat) :
    tracks ((shifted u).after t) (u.after t) := by
  induction t with
  | zero =>
    refine ⟨Nat.le_refl _,rfl,?_⟩
    intro i
    change (u.word <<< 1).testBit (i+1)=_
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]
    rfl
  | succ t ih =>
    rw [←Path.append,←Path.append u]
    exact tracks_next ih

def nextStart (s : Schedule) (i : Nat) :=
  if i=0 then 1776+start s 2387 else start s (i-1)

def Joined (s g : Schedule) (i : Nat) :=
  start g i=min (stop s i) (nextStart s i) ∧
  stop g i=max (stop s i) (nextStart s i)

def Writes (f : Map) (b : Bool) := f.b=0 ∧ f.c=(if b then full else 0) ∧ f.valid=full
def Copies (f : Map) := f.a=0 ∧ f.c=0 ∧ f.valid=full

end Rule30.TrackSpool.Quotient.Field.Chain
