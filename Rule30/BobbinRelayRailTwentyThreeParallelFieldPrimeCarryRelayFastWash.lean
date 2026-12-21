import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFastEdge

/-!
Correct one full period per sixty rays in a history of arbitrary length.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Shield.Fast
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Pair Pair.Prime
open Pair.Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {u v : Trace} {b d : Bool}

theorem regular (u : Trace) : sweep (history++u)=history++sweep u := by
  have h := locked true
  rw [sweep,Shield.longer,show walk history (raw true).testBit 20=history by decide +kernel,
    Profile.cover (n:=20) (Return.rest h) u]
  rfl

def batch (u : Trace) := sweep (sweep (sweep u))

theorem begin (u : Trace) (a : u.length=12*k+12) :
    ∃v,batch u=history++v ∧ v.length=12*k := by
  have l : (u.take 12).length=12 := by rw [List.length_take,a];omega
  have e : (u.drop 12).length=12*k := by rw [List.length_drop,a];omega
  obtain ⟨x,h,d⟩ := early (u.take 12) (u.drop 12)
  obtain ⟨y,f,g⟩ := early (sweep (u.take 12)) x
  obtain ⟨z,q,t⟩ := early (sweep (sweep (u.take 12))) y
  refine ⟨z,?_,t.trans (g.trans (d.trans e))⟩
  rw [List.take_append_drop] at h
  rw [batch,h,f,q,twelve l]

def rinse : Nat → Trace → Trace
  | 0,u => u
  | k+1,u => rinse k (batch u)

theorem leading (k : Nat) (u : Trace) : rinse k (history++u)=history++rinse k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [rinse,batch,regular,regular,regular,ih];rfl

theorem clean (k : Nat) (h : u.length=12*k) : rinse k u=stack k := by
  induction k generalizing u with
  | zero => rw [Nat.mul_zero,List.length_eq_zero_iff] at h;rw [h];rfl
  | succ k ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨v,e,g⟩ := begin u h
    rw [rinse,e,leading,ih g]
    rfl

end Field.Shield.Fast
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
