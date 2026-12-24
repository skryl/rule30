import Rule30.QueueDialFreshRegister

/-! Head, low and exhaustion are distinguished on the side already occupied at entry. High and low deletions choose different ranks for the next marker. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

namespace Entry
variable (p : CTS.Program) (w : Word)

def arrival (r : Nat) (b : Bool) := if b then r+3 else r+1

def rank : Nat → Nat
  | 0 => Bearing.level p w
  | n+1 => arrival (Gauge.rank p w n) ((flow p w n).headD false)

def mark (n : Nat) := Chase.depth p w (rank p w n)

theorem interval (n : Nat) :
    Bearing.level p w≤rank p w n ∧ rank p w n≤Gauge.rank p w n := by
  cases n
  · simp [rank,Gauge.rank]
  simp only [rank,arrival,Gauge.rank];split <;> omega

theorem forward (n : Nat) : mark p w n<mark p w (n+1) := by
  have g := interval p w n
  apply Chase.increasing _ _ _ g.1
  rw [rank,arrival];split <;> omega

theorem pin (n : Nat) : -↑(mark p w n+1:Nat)=(meter p w).tap (rank p w n) := by
  have h := Gauge.negative p w _ (interval p w n).1
  unfold mark Chase.depth Skate.distance
  omega

theorem units (n : Nat) :
    2^(rank p w n+1)*factor (Wake.last p w n)=Gauge.front p w n*2 := by
  cases n with
  | zero => simp [rank,Wake.last,factor,Gauge.front,Gauge.rank,Nat.pow_succ]
  | succ n =>
    have h : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
    rw [rank,Wake.last,Gauge.front,h]
    cases (flow p w n).headD false
    · change 2^(Gauge.rank p w n+2)*4=2^(Gauge.rank p w n+3)*2
      rw [Nat.pow_succ _ (Gauge.rank p w n+2)];omega
    change 2^(Gauge.rank p w n+3+1)*1=2^(Gauge.rank p w n+3)*2
    rw [Nat.mul_one,Nat.pow_succ _ (Gauge.rank p w n+3)]

def read (s m : Nat) (old : Option Bool) := decode old (digit p w m s)

theorem result (n : Nat) :
    read p w (Gauge.age p w n) (mark p w n) (Wake.last p w n)=(flow p w n).head? := by
  have g : Gauge.age p w n=2^(rank p w n+1)*
      (factor (Wake.last p w n)*(body (flow p w n)/2+1)) := by
    rw [←Nat.mul_assoc,units,Nat.mul_assoc,Gauge.front,Gauge.age,Gong.release]
    congr 1
    have := twice (flow p w n);omega
  rw [read,display p w _ _ (interval p w n).1 (pin p w n),g,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),logic]

end Entry

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
