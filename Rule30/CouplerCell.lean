import Rule30.CouplerLeadRead

/-! A stationary ten-cell program reloads after 22 ticks whenever
the following cell is low. We certify both eleven-tick transfers by
taking all possible eastern continuations at every tick. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 1200000

variable {x : Row} {a i : Int} {k t : Nat}

open Center.Masks (repeatBlock repeat_bit pre)

def block (n v : Nat) := repeatBlock (2^n) (2^v) (18-n)

def prev (p : Int) (goal : Nat) : Nat → Nat
  | 0 => goal
  | t+1 => admissible 18 p &&& pre 18 (bit (p-1)) (prev (p+39) goal t)

variable {n v m u goal : Nat} {p : Int}

theorem blockAt (e : n ≤ 18) :
    (block n v).testBit (word x a 18)=true ↔ word x a n=v := by
  rw [block,repeat_bit,←Nat.pow_add,Nat.add_sub_of_le e,
    decide_eq_true (short ..),Bool.true_and,Nat.testBit_two_pow,decide_eq_true_eq,Port.shrink _ _ _ _ e,eq_comm]

theorem checked (h : Band x a p 18 (prev p goal t)) :
    Band (run x t) a (p+39*↑t) 18 goal := by
  induction t generalizing x p with
  | zero => simpa [run,prev] using h
  | succ t ih =>
    rw [prev] at h
    have g := h.next (d:=false) (T:=prev (p+39) goal t)
      (fixed (by decide) (Nat.and_self _))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero] at g
    rw [Nat.add_comm,run_add,show p+39*↑(1+t:Nat)=p+39+39*↑t by omega]
    exact ih g

abbrev Maps (t n v m u : Nat) :=
  (block n v &&& prev 2 (block m u) t)=block n v

theorem transfer (hn : n≤18) (hm : m≤18)
    (ht : t%11=0) (f : Maps t n v m u) (b : Base x a 2) (w : word x a n=v) :
    Base (run x t) a 2 ∧ word (run x t) a m=u := by
  have d := congrArg (fun z => z.testBit (word x a 18)) f
  dsimp only at d
  rw [Nat.testBit_and,(blockAt hn).mpr w,Bool.true_and] at d
  have g := checked (x:=x) (a:=a) ⟨b,d⟩
  exact ⟨g.1.phase (by omega),(blockAt hm).mp g.2⟩

set_option maxHeartbeats 5000000 in
theorem up : Maps 11 11 0x1aa 12 0x88a := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem down : Maps 11 12 0x88a 10 0x1aa := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem alt : Maps 11 11 0x5aa 10 0x08a := by decide +kernel

end Rule30.Coupler.Wicket.Cell
