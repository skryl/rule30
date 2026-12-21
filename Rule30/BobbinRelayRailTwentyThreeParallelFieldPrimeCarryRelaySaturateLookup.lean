import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateRun

/-!
The active field admits every natural score on one input tape. Its output is the truth table entry, relative to the entry for zero, carried as a count and its complementary marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Shield (Frame)
variable (f : Nat → Bool)

def bit (f : Nat → Bool) (i : Nat) := Table.normalized f (min i 12)

def sensor (f : Nat → Bool) (s : Tape) :=
  let q := Table.compile f
  write q (device.load (pad (13-q.sum) s))

theorem account :
    let q := Table.compile f
    width q+(450+152*(13-q.sum))=9992 ∧ ticks q+(306+96*(13-q.sum))=6780 := by
  have e := Table.budget f
  simp only [width,ticks,Table.length]
  omega

theorem alignment : Frame (sensor f) 9992 (12*565) := by
  have p := (timed_write (Table.compile f)).thenDo
    (timed.thenDo (timed_pad (13-(Table.compile f).sum)))
  rw [(account f).1,(account f).2] at p
  exact p

theorem test (hn : 2≤n) (h : Running x n i false) (d : drop x n=sensor f s) :
    Running (steps x 6780) (n+9992) (bit f i).toNat (!(bit f i)) ∧
      drop (steps x 6780) (n+9992)=s := by
  obtain ⟨a,v⟩ := route hn h d
  rw [Table.lookup] at a
  obtain ⟨w,y⟩ := clamp (by omega) a v
  have z := rest (by omega) w y
  simp only [←steps_add,Nat.add_assoc] at z
  rw [(account f).1,(account f).2] at z
  unfold bit
  cases e : Table.normalized f (min i 12) <;> rw [e] at z <;> exact z

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
