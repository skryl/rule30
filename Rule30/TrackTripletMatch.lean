import Rule30.TrackTripletWire

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (next value adjacent adjust)

def close (u : Nat → Prop) (a b c : Nat) :=
  adjacent u a b ∧ adjacent u b c

def rhythm (a b c : Nat) := (b-a)%35=32 ∧ (c-b)%35=3

/-- High-only detector with arbitrary constant delay. -/
def alarm (u : Nat → Prop) := ∃a b c, close u a b c ∧ rhythm a b c

def lock (a b c : Nat) := a%35=26 ∧ b%35=23 ∧ c%35=26

/-- The absolute form can use a periodic clock and a three-state machine. -/
def locked (u : Nat → Prop) := ∃a b c, close u a b c ∧ lock a b c

theorem listens {u : Nat → Prop} (m : locked u) : alarm u := by
  obtain ⟨a,b,c,l,r⟩ := m
  have := l.1.2.1
  have := l.2.2.1
  unfold lock at r
  exact ⟨a,b,c,l,by unfold rhythm;omega⟩

theorem sound (h : Latch.Emitter P w H) (m : alarm (pulses P w d)) : H := by
  obtain ⟨a,b,c,l,r⟩ := m
  obtain ⟨i,_,rfl⟩ := l.1.1
  obtain ⟨j,_,rfl⟩ := l.2.1
  obtain ⟨k,_,rfl⟩ := l.2.2.2.1
  have f := (heard h ..).mp l.1
  have g := (heard h ..).mp l.2
  rw [rhythm,timing h d f,timing h d g] at r
  have bound (x p m : Nat) : value x p m<35 := Nat.mod_lt _ (by decide)
  have := bound (extra P) (i%8) (j-i)
  have := bound (extra P) (j%8) (k-j)
  obtain ⟨rfl,rfl⟩ := pair (x:=extra P) (Nat.mod_lt _ (by decide)) f g
    (by omega) (by omega)
  exact h.explicit.mp ⟨i,(high ..).mp f.1,(high ..).mp g.1,(high ..).mp g.2.2.1⟩

theorem isolated (P w : Word) (a : stream P w i=true)
    (b : stream P w (i+10)=true) : next (stream P w) i (i+10) := by
  refine ⟨a,by omega,b,?_⟩
  intro j t l
  have sep (x y : Nat) (z : stream P w x=true) (e : x<y)
      (u : stream P w y=true) : x+6≤y := by
    have : ForwardLoom.Trio.lag (stream P w) y+x+1≤y := by
      clear l t a b u
      induction y with
      | zero => omega
      | succ y ih =>
        rw [ForwardLoom.Trio.lag]
        rcases Nat.lt_or_eq_of_le (show x≤y by omega) with g|rfl
        · specialize ih g;split <;> omega
        rw [z];simp
    have := (bounds u).1
    omega
  cases e : stream P w j with
  | false => rfl
  | true =>
    have := sep _ _ a t e
    have := sep _ _ e l b
    omega

end Rule30.TrackTriplet
