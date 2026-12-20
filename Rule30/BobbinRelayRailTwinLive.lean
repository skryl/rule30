import Rule30.BobbinRelayRailTwinAdvance

/-! A shared record selects the forward gain from a computed front marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def bits : Nat := 0xc2c35da135b4b00ef13d5d9e49b08b8f06145e4469bfa5961901eb7105805261d0890498813532899f293d40c45f0a8b8ff94ed2c469b68f767901eba9bc18525c6a06fe98813532899f280f56d9e501eae1f293d5d9e407abb3c80f5c3e5eedf70efe161aed09ada5807789eaecf24d845c77f0a92e35037f4c51a6bfa5961901eadb3ca4f5767901eb7105805261d0890498813532899f293d40c45f0a8b8ff94ed2c469b68f767901eba9bc18525c7830a4c3b061525c7830a4b8ec18525c6a06fe98cefc7fae1f2f76fb8760
def record : Tape := bits.testBit

def marker (b : Bool) := if b then digits "01212020200" else digits "00001212120"

def head (b : Bool) : Nat :=
  if b then 0xd4fbd22017668823470 else 0xd4fbd22417668823470

theorem run {x : Tape} {n i : Nat} {b : Bool} {s : Forward.Track} {k : Nat}
    (hn : 2≤n) (e : Forward.inspect pulse [cold] s bits 0 pulse (marker b)=true)
    (l : Forward.length s=1648) (r : Forward.gain s=15*k)
    (h : Ready x n pulse (15*i) (marker b)) (w : Window x n 1648 record) :
    Ahead x (n+1648) (i+k) := by
  have z := Forward.advance (s:=s) (k:=i) hn e h (by rw [l];exact w)
  rw [l,r,Nat.add_zero (15*i),←Nat.mul_add] at z
  exact (ahead.mp z).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
