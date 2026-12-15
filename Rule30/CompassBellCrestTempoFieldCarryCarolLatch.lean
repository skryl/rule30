import Rule30.CompassBellCrestTempoFieldCarryCarolResult

/-! At every ordinary job, raising its actual popped zero from the untouched background permanently bars later launches at this receiver. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Compare (slab)
open Watched.Control.Seven.Edge.Sound (face beat normal)
open Watched.Control.Seven.Edge.Sound.Port (ordinaryWall)

def deck := slab ||| (slab<<<533)
def gate := deck>>>41

variable {x : Row} {j : Nat}

set_option exponentiation.threshold 1066 in
theorem two (j : Nat) : West (lay (place j) 0 deck) base (place j+1066) := by
  intro i l
  by_cases q : i≤place j
  · obtain ⟨k,rfl⟩ : ∃k : Nat,i=place j-↑k := ⟨(place j-i).toNat,by omega⟩
    rw [Canal.lower,place,periodic]
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=place j+1+↑k := ⟨(i-place j-1).toNat,by omega⟩
  rw [Canal.upper,base,deck,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : 533≤k
  · rw [decide_eq_true h,Bool.true_and,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (by decide +kernel : slab<2^533) (Nat.pow_le_pow_right (by decide : 0<2) h)),
      Bool.false_or,show ((place j+1+↑k-1)%533).toNat=k-533 by unfold place site origin at *;omega]
  rw [decide_eq_false h,Bool.false_and,Bool.or_false,show
    ((place j+1+↑k-1)%533).toNat=k by unfold place site origin at *;omega]

theorem atGate (j : Nat) :
    lay (place j) 0 deck=lay (place j+41) 12 gate := by
  exact Beacon.extend (t:=0) (n:=1) (p:=12) (by decide) (by unfold Beacon.recovers;decide +kernel)

theorem Band.deployed (a : Band x j false) :
    West (lay (place j+41) 12 (gate ^^^ 2^15)) (reverse x j 0 57) (place j+1066) := by
  have v : West base (run x (time j)) (place j+1800) := a.load
  have h := Beacon.reversed ((two j).trans (v.trim (by omega))) (place j+57)
  rw [atGate,show place j+57=place j+41+1+↑(15:Nat) by omega,Canal.complement] at h
  rw [reverse,show place j+57=place j+41+1+↑(15:Nat) by omega]
  exact h

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option Elab.async false

theorem Band.block (a : Band x j false) : Canal.Off (reverse x j 0 57) (place j+41) :=
  Beacon.hold (u:=573) (by decide +kernel) (a.deployed.trim (by omega))

theorem Band.closed (a : Band x j false) (t : Nat) :
    face (change x j 0 57 t)=beat t := by
  rw [change,Canal.Chime.splice]
  split
  · have g := Beacon.Past.guard (t:=t) a.before (by unfold time at *;omega)
    rw [←show face (run base t)=beat t from ordinaryWall.2.1 t]
    unfold face
    rw [g _ (by omega),g _ (by omega),g _ (by omega),g _ (by omega)]
  let y := reverse x j 0 57
  have h (k : Nat) : Lower (run y k) (place j+41) (12+k) := by
    induction k with
    | zero => exact (a.deployed.trim (by omega)).copy (Canal.lower _ _ _)
    | succ k ih => exact ih.next (by simpa using a.block 0 k)
  apply normal
  have u := Canal.Fork.westward (h (t-(time j+0))) (distance j+1)
  rw [show place j+41-41*↑(distance j+1:Nat)=0 by rw [←position];unfold Canal.site;omega] at u
  apply u.phase
  unfold distance time epoch rank at *
  omega

end Rule30.ForwardLoom.Carol
