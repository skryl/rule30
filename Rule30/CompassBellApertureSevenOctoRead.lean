import Rule30.CompassBellApertureSevenOctoTable

namespace Rule30.Watched.Control.Seven.Edge.Octo
open FeedRail

def periods (s : State) := (delay s-129+69)/70
def ticks (s : State) := 129+70*periods s-delay s

set_option maxHeartbeats 50000000
set_option maxRecDepth 50000

theorem sliced (s : State) :
    periods s≤2 ∧ 7*rounds s+ticks s=129+70*(4+periods s) ∧
    sliceCheck (periods s) (ticks s) (span s) (word s)=true := by decide +revert +kernel

theorem information {N : Nat} (u : 6≤N) (s : State) :
    Prefix (run (flight N s) (time N)) (span s) (word s) := by
  obtain ⟨v,w,c⟩ := sliced s
  let k := N-4-periods s
  have h := transit ready (valid s) k (periods s)
  rw [←shiftFlight,show 4+(k+periods s)=N by unfold k;omega] at h
  have e : time N=7*rounds s+70*k+ticks s := by unfold time k;omega
  have q := quiet (N:=N) (by omega) s
  rw [e] at q ⊢
  exact h.slice q c

abbrev Port := Fin 3

def position (r : Nat) (k : Port) := 15*r+[17,18,21][k.val]!
def signal (s : State) (k : Port) := ([23,210,180][k.val]! : Nat).testBit s.val

theorem coded (k : Port) (s : State) :
    1<position 0 k ∧ position 0 k≤span s ∧
    (word s).testBit (position 0 k-1)=signal s k := by decide +revert +kernel

theorem distinguish (s z : State) :
    signal s 0=signal z 0 ∧ signal s 1=signal z 1 ∧ signal s 2=signal z 2 ↔ s=z := by
  decide +revert +kernel

theorem majority (a b c : Bool) :
    signal (index a b c) 0=(!(a && b || a && c || b && c)) := by decide +revert +kernel

theorem movedCode {n : Nat} (u : 6≤n) (r : Nat) (s : State) (k : Port) :
    run (flight (n+r) s) (time n) (position r k)=signal s k := by
  obtain ⟨a,b,q⟩ := coded k s
  have w := information u s (position 0 k-1) (by omega)
  have l : position r k=15*r+position 0 k := by simp [position]
  rw [shiftFlight,moved,shift,
    show (↑(position r k)-↑(15*r:Nat):Int)=1+↑(position 0 k-1:Nat) by omega,w,q]

end Rule30.Watched.Control.Seven.Edge.Octo
