import Rule30.CompassBellCrestSplitBody
import Rule30.CompassBellCrestFoldBase

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open Pulse (Word)

abbrev Data := List (Nat×Nat)
def even (p : Nat×Nat) := p.1%2=p.2%2
def high (p : Nat×Nat) := decide (p.1%2=1)
def half (p : Nat×Nat) := (p.1/2,p.2/2)
def down (xs : Data) := xs.map half
def Tied (xs : Data) := ∀p∈xs,even p
def Equal (xs : Data) := ∀p∈xs,p.1=p.2

def part (p : Nat×Nat) := mirror (Rise.pair p.1 p.2)
def frame (xs : Data) := xs.flatMap part
def tail (b : Bool) := if b then P else Q
def body (u : Word) := u.flatMap tail
def paper (xs : Data) (u : Word) := frame xs++body u

def front (p : Nat×Nat) := p.1+p.2
def units (p : Nat×Nat) := 2*front p+2
def width : Data → Nat
  | [] => 0
  | p::xs => units p+width xs
def span (xs : Data) (n : Nat) := width xs+2*n

inductive Break : Data → Nat → Bool → Prop
  | now {p xs} (h : ¬even p) : Break (p::xs) (front p) (high p)
  | later {p xs k b} (h : even p) (g : Break xs k b) : Break (p::xs) (units p+k) b

inductive Found : Data → Nat → Nat → Bool → Prop
  | now {xs n k b} (h : Break xs k b) : Found xs n k b
  | later {xs n k b} (h : Tied xs) (g : Found (down xs) (2*n) k b) :
      Found xs n (span xs n+k) b

variable {xs : Data} {p : Nat×Nat} {i k n : Nat} {b : Bool}

theorem partSize (p : Nat×Nat) : (part p).length=4*units p := by
  have g (u : Word) : (mirror u).length=8*u.length+8 := by
    induction u with
    | nil => rfl
    | cons b u ih => rw [mirror,List.length_append,List.length_append,size,size,ih,
        List.length_cons];omega
  rw [part,g,Rise.sizePair,units,front];omega

theorem frameSize (xs : Data) : (frame xs).length=4*width xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (part p++frame xs).length=_
    rw [List.length_append,partSize,ih,width];omega

theorem bodySize (u : Word) : (body u).length=8*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (tail b++body u).length=_
    rw [List.length_append,ih,show (tail b).length=8 by cases b <;> rfl,List.length_cons]
    omega

theorem paperSize (xs : Data) (u : Word) :
    (paper xs u).length=4*span xs u.length := by
  rw [paper,List.length_append,frameSize,bodySize,span];omega

theorem growing (u : Word) : Block start start (body u) (body (Split.grow u)) := by
  induction u with
  | nil => exact stay _
  | cons b u ih =>
    have e : Block start start (tail b) (tail b++tail (!b)) := by
      cases b <;> unfold Block <;> decide +kernel
    change Block _ _ _ (tail b++(tail (!b)++body (Split.grow u)))
    rw [←List.append_assoc]
    exact e.append ih

theorem clean (e : even p) : Block start start (part p) (part (half p)) := by
  unfold even at e
  have z := mirrored false (Rise.pair p.1 p.2)
    (by rw [Rise.sizePair];change _=0;omega)
  rw [Split.middleStep,show Split.reduced p.1 p.2=p.2/2 by unfold Split.reduced;omega] at z
  exact z

theorem moves (e : Tied xs) (u : Word) :
    Block start start (paper xs u) (paper (down xs) (Split.grow u)) := by
  have q : Block start start (frame xs) (frame (down xs)) := by
    induction xs with
    | nil => exact stay _
    | cons p xs ih =>
      exact (clean (e p (by simp))).append (ih (fun a h => e a (by simp [h])))
  exact q.append (growing u)

theorem triggered (e : Break xs k b) (u : Word) : Cut start (paper xs u) (4*k+1) := by
  have q : Cut start (frame xs) (4*k+1) := by
    induction e with
    | @now p xs h =>
      unfold even at h
      have z := marked false (Rise.pair p.1 p.2)
        (by rw [Rise.sizePair];change _≠0;omega)
      rw [Rise.sizePair] at z
      exact z.append (frame xs)
    | @later p xs k b h _ ih =>
      have z := ih.prepend (clean h)
      rw [partSize,show 4*units p+(4*k+1)=4*(units p+k)+1 by omega] at z
      exact z
  exact q.append (body u)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
