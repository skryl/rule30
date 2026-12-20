import Rule30.LampStopMeterStationaryRead

/-!
One 96-ray switch for set intersection. It has two independent
20-ray input ports. Three cases transmit a live register with zero
data, at the same delay. In the fourth case a two-pulse report
appears independently of all eastern data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Intersect
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

def port (b : Bool) : Nat := if b then 0x5d47c else 0x51f17

def mix (a b : Bool) : Nat :=
  0x28f8a3e28 + 2^35 * port a + 2^55 * port (!b) + 2^75 * 0x1f147c

def path (a b : Bool) :=
  if a then parse "000110" else if b then parse "001100" else parse "001010"

theorem fields (a b : Bool) (r : Fin 96) :
    (mix a b).testBit r.val=
      if r.val<35 then (0x28f8a3e28:Nat).testBit r.val
      else if r.val<55 then (port a).testBit (r.val-35)
      else if r.val<75 then (port (!b)).testBit (r.val-55)
      else (0x1f147c:Nat).testBit (r.val-75) := by
  revert a b r
  decide +kernel

theorem pins (a b : Bool) :
    (mix a b).testBit 38=a ∧ (mix a b).testBit 55=b := by
  cases a <;> cases b <;> decide

theorem start (g : Window x (n+2) (94+2) (mix true true).testBit) :
    Running x (n+2+96) 2 false := by
  have s : Future x (n+2+(94+2)) ((stack 2).reverse++register false) := by
    apply free_ok (Range.inside g)
    decide +kernel
  obtain ⟨p,q⟩ := Live.split s
  exact ⟨p,⟨q⟩⟩

theorem widthPath (a b : Bool) : width (path a b)=96 := by cases a <;> cases b <;> rfl

theorem relay (a b : Bool) : Works (register false) (register false) (path a b) 5 := by
  cases a
  · cases b
    · exact Link.e16.follow (Link.e37.follow (Link.e81.follow (Link.e6.follow (Link.e94.follow Link.e26))))
    exact Link.e16.follow (Link.e37.follow (Link.e81.follow (Link.e44.follow (Link.e6.follow Link.e26))))
  exact Link.e16.follow (Link.e37.follow (Link.e4.follow (Link.e94.follow (Link.e94.follow Link.e26))))

theorem layout (z : (a && b)=false) (g : Window x n 96 (mix a b).testBit) :
    drop x n=prefixTape (path a b) (drop x (n+96)) := by
  funext r
  by_cases l : r<96
  · have f : ∀u v, (u && v)=false → ∀j : Fin 96,
        (mix u v).testBit j.val=prefixTape (path u v) empty j.val :=
      by decide +kernel
    exact (g r l).trans ((f a b z ⟨r,l⟩).trans (early _ _ _ _ (by rw [widthPath];exact l)))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 96≤r)
  rw [←widthPath a b,late,drop,drop,Nat.add_assoc]

theorem skip (hn : 2≤n) (z : (a && b)=false) (g : Window x n 96 (mix a b).testBit)
    (h : Running x n i false) : Running x (n+96) (i+5) false := by
  have r := elapsed (relay a b) hn h (layout z g)
  rwa [widthPath] at r

end Field.Machine.Finite.Beacon.Intersect

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
