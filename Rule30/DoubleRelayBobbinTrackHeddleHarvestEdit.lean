import Rule30.DoubleRelayBobbinTrackHeddleHarvestRead

/-! A one-cell edit of a generated digit and the next live control
point. The eastern data are the actual continuation after the edit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Packet
set_option Elab.async false
set_option maxHeartbeats 2000000

open Plan.Packed (join)

variable (east : Row)

def origin := board east false false
def dirty := service (run (origin east) 33) false
def recovered := run (dirty east) 10

/-- Only the one transition into tick 34 is interrupted. -/
def event (t : Nat) :=
  if t<34 then run (origin east) t else run (dirty east) (t-34)

theorem change_at (j : Int) :
    event east 34 j=if j=5 then false else run (origin east) 34 j := by
  rw [show 34=33+1 by decide,run_add]
  rfl

theorem early (t : Nat) (l : t<34) :
    event east t=run (origin east) t := if_pos l

theorem late (t : Nat) :
    event east (34+t)=run (dirty east) t := by
  rw [event,if_neg (by omega),Nat.add_sub_cancel_left]

theorem later (t : Nat) :
    event east (44+t)=run (recovered east) t := by
  rw [show 44+t=34+(10+t) by omega,late,run_add];rfl

theorem restored : Hold.Safe (recovered east) true :=
  restart ((held east false false).cycle 3) false

/-- A window cut two cells further east. -/
private theorem shift {x : Row} {j : Int} {k z : Nat} (p : Has x j (k+2) z) :
    Has x (j+2) k (z >>> 2) := by
  intro i l
  rw [Nat.testBit_shiftRight,p _ (by omega)]
  congr 1
  omega

private theorem patch {x : Row} {k z : Nat} (p : Has x 5 k z) :
    Has (Settle.put x 5 false) 5 k (Link.put z false) := by
  intro i l
  cases i with
  | zero =>
    rw [Link.put,Nat.testBit_zero,Settle.put,Int.natCast_zero,Int.add_zero,if_pos rfl]
    simp
  | succ i =>
    rw [Link.put,Nat.testBit_succ,show (z/2*2+false.toNat)/2=z/2 by simp,
      ←Nat.testBit_succ,p _ l,Settle.put,if_neg (by omega)]

def afterEdit :=
  let z := Settle.rounds (payload false false) 3
  let w := Link.put (evolve z 1 >>> 2) false
  evolve (join 1 15 0xd5a w) 10 >>> 2

theorem extend (m : Nat) (r : Has (origin east) 2 (m+44) (payload false false)) :
    Has (recovered east) 2 m afterEdit := by
  have g := held east false false
  have p := Settle.throughRounds g.1 r 3 (m+11) (by omega)
  have q := shift (k:=m+2+5) (p.after 1 (by omega))
  exact shift (k:=m) (advance (g.cycle 3) false (patch q))

theorem resume : Has (recovered east) 2 126 afterEdit :=
  extend east 126 (Settle.launched ..).2

private theorem data : ∀n : Fin 12,
    (altered (2+n.val)).tape.head?=some (bit (Settle.rounds afterEdit n.val)) := by
  decide +kernel

theorem edited (k : Nat) (l : k<14) :
    (altered k).tape.head?=some (event east (date k) 5) := by
  match k with
  | 0 =>
    rw [early _ _ (by decide)]
    exact (sweeps east false false 0 (by decide)).1
  | 1 =>
    rw [show date 1=34 by decide,change_at];rfl
  | n+2 =>
    rw [show date (n+2)=44+(11*n+1) by unfold date;omega,
      later,sample (restored east) (resume east) _ (by omega), Nat.add_comm n 2]
    exact data ⟨n,by omega⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
