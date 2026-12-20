import Rule30.LampStopMeterStationaryRead

/-!
An equality switch. Each input chooses its own part of a 76-cell
record. Equal pairs transmit either register state with the same
lag. Unequal pairs start a new comparison result regardless of
all material to the east, with two pulses and the higher-order bit
of the first input as the live bit. Bits are packed east to west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Compare
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

def tile (a : Bool) : Nat :=
  if a then 0xf8a3e28f8a3e28f8ba8 else 0xf8a3e2ea3e28f8a3e28

def mix (a b : Bool) := (tile a)%2^31 + ((tile b)/2^31)*2^31

def path (a : Bool) := if a then parse "10000" else parse "00010"

theorem relay (a c : Bool) : Works (register c) (register c) (path a) 4 := by
  cases a <;> cases c
  · exact Link.e16.follow (Link.e37.follow (Link.e4.follow (Link.e94.follow Link.e26)))
  · exact Link.e26.follow (Link.e16.follow (Link.e37.follow (Link.e81.follow Link.e6)))
  · exact Link.e89.follow (Link.e11.follow (Link.e37.follow (Link.e4.follow Link.e26)))
  exact Link.e94.follow (Link.e26.follow (Link.e16.follow (Link.e37.follow Link.e4)))

theorem length (a : Bool) : width (path a)=76 := by cases a <;> rfl

theorem launch (v : a≠b) (g : Window x (n+2) (74+2) (mix a b).testBit) :
    Running x (n+2+76) 2 a := by
  have s : Future x (n+2+(74+2)) ((stack 2).reverse++register a) := by
    apply free_ok (Range.inside g)
    cases a <;> cases b <;> first | contradiction | decide +kernel
  obtain ⟨p,q⟩ := Live.split s
  exact ⟨p,⟨q⟩⟩

theorem same (g : Window x n 76 (mix a a).testBit) :
    drop x n=prefixTape (path a) (drop x (n+76)) := by
  funext r
  by_cases l : r<76
  · have f : ∀u,∀j : Fin 76,(mix u u).testBit j.val=prefixTape (path u) empty j.val :=
      by decide +kernel
    exact (g r l).trans ((f a ⟨r,l⟩).trans (early _ _ _ _ (by rw [length];exact l)))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 76≤r)
  rw [←length a,late,drop,drop,Nat.add_assoc]

theorem skip (hn : 2≤n) (h : Running x n i c) (g : Window x n 76 (mix a a).testBit) :
    Running x (n+76) (i+4) c := by
  have r := elapsed (relay a c) hn h (same g)
  rwa [length] at r

end Field.Machine.Finite.Beacon.Compare

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
