import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateTable

/-!
Compose all loads and internal inverse histories. Equal-width idle fields balance the total duration across all truth tables.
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

def write : List Nat → Tape → Tape
  | [], s => s
  | r::q, s => jump r (write q s)

def width (q : List Nat) := 582*q.length+152*q.sum
def ticks (q : List Nat) := 402*q.length+96*q.sum

theorem width_cons (r : Nat) (q : List Nat) :
    width (r::q)=582+152*r+width q := by
  rw [width,List.length_cons,List.sum_cons,width];omega

theorem ticks_cons (r : Nat) (q : List Nat) :
    ticks (r::q)=402+96*r+ticks q := by
  rw [ticks,List.length_cons,List.sum_cons,ticks];omega

theorem timed_write (q : List Nat) : Frame (write q) (width q) (ticks q) := by
  induction q with
  | nil => exact Frame.plain (Flag.tiles [])
  | cons r q ih =>
    rw [width_cons,ticks_cons]
    exact (time_jump r).thenDo ih

theorem route {q : List Nat} (hn : 2≤n) (h : Running x n i false) (d : drop x n=write q s) :
    Running (steps x (ticks q)) (n+width q) (eval q i) false ∧
      drop (steps x (ticks q)) (n+width q)=s := by
  induction q generalizing x n i with
  | nil => exact ⟨h,d⟩
  | cons r q ih =>
    obtain ⟨a,p⟩ := move hn h d
    rw [ticks_cons,width_cons,steps_add,←Nat.add_assoc,eval]
    exact ih (by omega) a p

def pad : Nat → Tape → Tape
  | 0, s => s
  | k+1, s => tape idle (reserve 8 (pad k s))

theorem timed_pad (k : Nat) : Frame (pad k) (152*k) (96*k) := by
  induction k with
  | zero => exact Frame.plain (Flag.tiles [])
  | succ k ih =>
    rw [show 152*(k+1)=152+152*k by omega,show 96*(k+1)=96+96*k by omega]
    exact ((Frame.plain (Flag.tiles idle)).delay 8).thenDo ih

theorem rest (hn : 2≤n) (h : Running x n i b) (d : drop x n=pad k s) :
    Running (steps x (96*k)) (n+152*k) i b ∧ drop (steps x (96*k)) (n+152*k)=s := by
  induction k generalizing x n with
  | zero => exact ⟨h,d⟩
  | succ k ih =>
    obtain ⟨a,p,y⟩ := Weight.Six.carry (idle_ok b) hn h.pulses h.mark d
    rw [show 152*(k+1)=152+152*k by omega,show 96*(k+1)=96+96*k by omega,
      steps_add,←Nat.add_assoc]
    exact ih (by omega) ⟨a,p⟩ y

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
