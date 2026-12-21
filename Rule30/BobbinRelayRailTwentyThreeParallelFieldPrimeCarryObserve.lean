import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarrySlots

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
The pulse before the marker can be arbitrarily long. No such pass can
produce the word. Once fewer than six pulses remain, its exact first hit
is forced by the current label and the remaining pulse count.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

theorem pause (h : AtPlate x n (i+j) b) :
    AtPlate (steps x (12*i)) n j b :=
  ⟨h.live.delay,h.live.pulses.split.1.stock h.field steady⟩

namespace Slots

def Event (x : Tape) (n t : Nat) := Check.Face 61 (steps x t) (n+41+t)

private theorem combine {a : Trace} (g : Distance x n i)
    (p : Mark (steps x (12*i)) n a) :
    Horizon.Seen x n (input i a).length (Horizon.encode (input i a)) := by
  rw [Horizon.exact_word]
  apply g.future.join
  rw [List.length_reverse,stack,train_size]
  exact p.future

theorem quiet (h : AtPlate x n i b) (l : 6≤i) (e : t<240) : ¬Event x n t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have a := h.live.pulses.split.1.future
  have f := (Horizon.exact_word _).mpr a
  have g := Check.checked 61 (window h.field) f idle e
  exact fun m => Bool.noConfusion (g.mp m).1

private theorem lastOdd (hn : 2≤n) (h : AtPlate x n r true) (hi : 3≤r) (hr : r<6)
    (l : t≤offset true r) : Event x n t ↔ t=offset true r := by
  obtain ⟨a,d,e⟩ := oddEnd ⟨r-3,by omega⟩
  dsimp only at a d e
  rw [Nat.add_sub_of_le hi] at a d e
  by_cases w : t<12*r+168
  · have f := combine h.live.pulses h.live.marker
    have z := Check.checked 61 (window h.field) f a w
    exact iff_of_false (fun m => Bool.noConfusion (z.mp m).1) (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt w)
  rw [show r=r+0 by rfl] at h
  have u := pause h
  have p := spin hn u
  have y : Mark (steps (steps x (12*r)) 168) (n+240) (prolonged true) :=
    (Weight.cross (reach true) hn u.live (u.field.trans reload)).2
  have f := (Horizon.exact_word _).mpr y.future
  have z := Check.checked 61 (window p.field) f d
    (show k<offset true r-(12*r+168)+1 by omega)
  rw [Event,steps_add,steps_add,
      show n+41+(12*r+168+k)=n+240+(12*r-31)+k by omega,z]
  simp only [true_and]
  omega

theorem arrive (hn : 2≤n) (h : AtPlate x n r b) (hr : r<6) (l : t≤offset b r) :
    Event x n t ↔ t=offset b r := by
  cases b
  · obtain ⟨p,q,_⟩ := write hn h.live (h.field.trans reload)
    have f := combine p q
    have z := Check.checked 61 (shifted h.field) f (even ⟨r,hr⟩)
      (show t<offset false r+1 by omega)
    rw [show n+14+27=n+41 by omega] at z
    exact z.trans (by simp)
  by_cases k : r<3
  · have f := combine h.live.pulses h.live.marker
    have z := Check.checked 61 (window h.field) f (oddStart ⟨r,k⟩)
      (show t<offset true r+1 by omega)
    exact z.trans (by simp)
  exact lastOdd hn h (by omega) hr l

end Slots

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
