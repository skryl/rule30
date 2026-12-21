import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanTrail

/-! Three intermediate interfaces of the second neutral
pad. Their active trit traces are taken directly from the checked
factorization of that pad. Each agrees with the quiet computation
long enough to exclude an earlier visit to the stationary word. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 99000
set_option maxHeartbeats 550000000
set_option exponentiation.threshold 12000

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Checkpoint

open Field.Pair.Prime (Cut parts)

def span : List Cut → Nat → Nat
  | [],_ => 0
  | (l,_)::_,0 => l+2
  | (l,_)::u,i+1 => l+2+span u i

def seen : List Cut → Nat → Trace
  | [],_ => []
  | (_,v)::_,0 => v
  | _::u,i+1 => seen u i

theorem shorter {u : List Cut} {a b : Trace} {m w i : Nat}
    (f : parts a b u m w=true) (e : i<u.length) :
    parts a (seen u i) (u.take i) (span u i) w=true := by
  induction u generalizing a m w i with
  | nil => simp at e
  | cons c u ih =>
    obtain ⟨l,t⟩ := c
    rw [parts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
    cases i with
    | zero =>
      rw [span,seen,List.take_zero,parts,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
      exact ⟨by omega,f.1.2⟩
    | succ i =>
      rw [span,seen,List.take_succ_cons,parts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Nat.add_sub_cancel_left]
      exact ⟨⟨by omega,f.1.2⟩,ih f.2 (by simpa using e)⟩

structure Pad (i z d : Nat) : Prop where
  bound : i<split1.length
  rays : span split1 i=z
  size : 2≤z ∧ z≤715
  length : d≤(seen split1 i).length
  same : (seen split1 i).take d=emit z (Rearm.carrier 0 d) (Carrier29.start false)

theorem one : Pad 30 481 322 := by constructor <;> decide +kernel
theorem two : Pad 40 645 431 := by constructor <;> decide +kernel
theorem three : Pad 43 698 474 := by constructor <;> decide +kernel

variable {x y : Row} {n t z i d : Nat}

theorem Pad.relay (g : Pad i z d) (l : 2≤n) (h : Trail x y n t)
    (a : Shows (frame x t) n (stage 1)) (w : Carrier29.Slot (frame x t) n false 0)
    (q : Quiet (frame y t) n 0) : Trail x y (n+z) (t+d) := by
  have r : Strip (frame x t) n z (Carrier29.start false) := fun j e => w j (Nat.lt_of_lt_of_le e g.size.2)
  have y₀ : Strip (frame y t) n z (Carrier29.start false) := by
    rw [Strip,←h t (Nat.le_refl _)]
    exact r
  have c : Before (frame y t) n 0 d := fun j _ => q j
  have y' := y₀.visible g.size.1 c.seen
  rw [←g.same] at y'
  have v := shorter Rim.ok1 g.bound
  rw [g.rays] at v
  have f := r.piece l a ⟨_,v⟩
  have f' : Shows (frame x t) (n+z) ((seen split1 i).take d) := by
    intro j e
    rw [List.getElem_take]
    exact f j (by rw [List.length_take] at e;omega)
  have u := (h.west (show n≤n+z by omega)).extend (by omega) f' y'
  rw [List.length_take,Nat.min_eq_left g.length] at u
  exact u

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Checkpoint
end Rule30.LampStop.Carrier29.Rim
