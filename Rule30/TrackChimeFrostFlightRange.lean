import Rule30.TrackChimeFrostFlightSweep

/-! In the singleton clock, the first missing bit has a unique
depth for each power of two. A depth is an actual westbound
flight distance, including the half-hop for an odd index. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def singleton : Clock where
  x := spark
  d := 15
  P := 1
  E := 0
  B := fun k => 2*2^k
  H := anchor 1
  L := by
    intro k
    have l := Nat.two_pow_pos k
    rw [Nat.one_mul,Ruler.frame,show 15-↑(2*2^k:Nat)+↑(2^k:Nat)=(15:Int)-↑(2^k:Nat) by omega,
      (edgeSpark.after _).1,edgeSpark.2 _ (by omega)]
    decide

def depth (r : Nat) := singleton.distance r-1

theorem positive (r : Nat) : 1≤singleton.distance r := by
  have c := (singleton.change r).1
  by_cases z : singleton.distance r=0
  · rw [Clock.tap,z,Int.natCast_zero,Int.sub_zero,singleton.fixed _ _ (Int.le_refl _)] at c
    contradiction
  omega

theorem place (r : Nat) : singleton.tap r=14-↑(depth r) := by
  have y := positive r
  change (15:Int)-↑(singleton.distance r)=_
  unfold depth
  omega

theorem ordered (i j : Nat) (h : i<j) : depth i<depth j := by
  have a := positive i
  have b := Sieve.strict singleton h
  unfold depth
  omega

theorem passage (r a s : Nat) (h : a%2=1) :
    flightTo spark (2^r*a) s ↔ s≤depth r := by
  have g := Short.odd singleton r a h
  rw [place,show singleton.P=1 from rfl,Nat.one_mul] at g
  change Pulse.Signal spark (2^r*a) (14-↑(depth r)) true at g
  rw [restoredBy edgeSpark (anchor _)]
  constructor
  · intro v
    by_cases e : s≤depth r
    · exact e
    have b := g.1
    rw [v _ (by omega),Bool.xor_true] at b
    simp at b
  exact fun t i l => g.2 i (by omega)

theorem failureAt (r a s : Nat) (h : a%2=1) :
    breaks spark (2^r*a) s ↔ s=depth r := by
  have v : breaks spark (2^r*a) s ↔ flightTo spark (2^r*a) s ∧ ¬flightTo spark (2^r*a) (s+1) := by
    rw [breaks,sweep]
    cases here spark (2^r*a) s <;> simp
  rw [v,passage _ _ _ h,passage _ _ _ h]
  omega

theorem multiple (n r : Nat) (g : flightTo spark n (depth r)) : 2^r ∣ n := by
  by_cases q : n=0
  · rw [q];exact Nat.dvd_zero _
  obtain ⟨j,a,e,z⟩ := Sieve.valuation n (by omega)
  rw [e,passage _ _ _ z] at g
  have l : r≤j := by
    by_cases s : j<r
    · have := ordered j r s;omega
    omega
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ l) ⟨_,e⟩

theorem returnAt (r a : Nat) (h : a%2=1) :
    firstPass spark (2^r*a) (depth r) (2^r*a+2^r) := by
  have l := Nat.two_pow_pos r
  refine ⟨(failureAt _ _ _ h).mpr rfl,by omega,?_,?_⟩
  · obtain ⟨k,c,e,z⟩ := Sieve.valuation ((a+1)/2) (by omega)
    rw [←Nat.mul_succ,show a.succ=2*(2^k*c) by omega,←Nat.mul_assoc,←Nat.pow_succ,
      ←Nat.mul_assoc,←Nat.pow_add,passage _ _ _ z]
    exact ordered _ _ (by omega)
  intro u b c f
  obtain ⟨k,e⟩ := multiple _ _ f
  have m := Nat.lt_of_mul_lt_mul_left (show 2^r*a<2^r*k by omega)
  have p := Nat.mul_le_mul_left (2^r) m
  rw [Nat.mul_succ] at p
  omega

end Rule30.TrackChime.Frost.Flight
