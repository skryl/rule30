import Rule30.CompassBellCrestDeckSignal

/-!
The word and depth can be recovered for a deck of any fixed
height. A passive frame readout only has to be correct on live
prefixes. It cannot affect either detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Deck
open Pulse (Word)
open Plan (Target)
open Plan.Target (window)
open Aligned (Before frame)
open Padded (offset blocks extract saved unpacked generation)

variable {p : Target} (a : Deck p)

def lengthOf (z : Word) := z.length/3/(blocks p a.height+1)
def original (z : Word) := extract (z.drop (3*(z.length/3-a.lengthOf z)))

theorem length (w : Word) : a.lengthOf (a.address w)=w.length := by
  rw [lengthOf,assigned,Nat.mul_div_cancel_left _ (by decide),offset]
  by_cases h : w.length=0
  · rw [h,Nat.add_zero,Nat.max_eq_left (by omega),Nat.one_mul,Nat.div_eq_of_lt (by omega)]
  rw [Nat.max_eq_right (by omega),←Nat.mul_succ,Nat.mul_div_cancel _ (by omega)]

theorem input (w : Word) : a.original (a.address w)=w := by
  rw [original,length,assigned,Nat.mul_div_cancel_left _ (by decide),Nat.add_sub_cancel,
    ←a.counted,address]
  change extract ((Aligned.image (a.requests w) w).drop (3*(a.requests w).length))=_
  rw [saved,unpacked]

def Correct (f : Word → Nat → p.Frame) :=
  ∀ w d, Before p (p.start w) d → f w d=frame p (p.start w) d

def result (f : Word → Nat → p.Frame) (r : Word × Nat) : p.Frame :=
  let w := a.original r.1
  f w (Padded.depth p w r.2)

def read (f : Word → Nat → p.Frame) (v : Word) := (Scope.recover v).map (a.result f)

variable {w : Word} {d : Nat} {f : Word → Nat → p.Frame}

theorem decoded (g : Correct f) (h : Before p (p.start w) d) :
    a.result f (a.address w,offset p w d)=frame p (p.start w) d := by
  simp only [result,input,generation]
  exact g w d h

theorem complete (g : Correct f) (h : Before p (p.start w) d)
    {R : Nat} (l : Scope.radius (a.address w) (offset p w d)≤R) :
    a.read f (window (a.scene w d) R)=some (frame p (p.start w) d) := by
  rw [read,scene,Scope.complete (a.live h) l]
  exact congrArg some (a.decoded g h)

theorem sound (g : Correct f) (h : Before p (p.start w) d) (R : Nat) :
    a.read f (window (a.scene w d) R)=some (frame p (p.start w) d) ∨
    a.read f (window (a.scene w d) R)=none := by
  rw [read,scene]
  rcases Scope.sound (a.live h) R with e|e
  · rw [e];exact .inl (congrArg some (a.decoded g h))
  rw [e];exact .inr rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Deck
