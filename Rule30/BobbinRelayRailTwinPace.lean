import Rule30.BobbinRelayRailTwinAdvance

/-! A persistent front selector with two exact speeds under one periodic stock. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def bits : Nat := 0xc2a2e3bf8545c7830a4b8f0614971d830a2f2234dfd2c51a6da3dd9e407ab6cf293d5d9e501eaecf24d845c7fca7696234d6d2c469bfa633bf1feb87ca03d70f949eadb3cbddbee1dfc2a4b8f061498760c2a2e3c185261df
def record : Tape := bits.testBit

def marker (b : Bool) := if b then digits "021201220" else digits "021200212212"

def head (b : Bool) : Nat :=
  if b then 0xc2b5d4a7d11a3000 else 0xc2b5d487d11a3000

def speed (b : Bool) : Nat := if b then 33 else 34

theorem run {x : Tape} {n i : Nat} {b : Bool} {s : Forward.Track} {k : Nat}
    (hn : 2≤n) (e : Forward.inspect pulse (marker b) s bits 0 pulse (marker b)=true)
    (l : Forward.length s=708) (r : Forward.gain s=15*k)
    (h : Ready x n pulse (15*i) (marker b)) (w : Window x n 708 record) :
    Ready x (n+708) pulse (15*(i+k)) (marker b) := by
  have z := Forward.advance (s:=s) (k:=i) hn e h (by rw [l];exact w)
  rw [l,r,Nat.add_zero (15*i),←Nat.mul_add] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
