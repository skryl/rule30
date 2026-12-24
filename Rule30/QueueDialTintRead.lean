import Rule30.QueueDialTintWire

/-! At a command appointment the stationary packet carries the
head and an exhaustion distinction. The same packet can occur at
other times. The gate selecting appointments remains external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
open Pulse (Word)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

def decode : Option Packet → Option Bool
  | some (0,false) => some false
  | some (2,_) => some true
  | _ => none

variable (p : CTS.Program) (w : Word)

theorem unit (n : Nat) : power p w (3*n)=Gauge.front p w n*2 := by
  rw [power,rank,show Bearing.level p w+1+3*n=Gauge.rank p w n+1 by unfold Gauge.rank;omega,
    Nat.pow_succ,Gauge.front]

theorem exhausted (n : Nat) (e : flow p w n=[]) :
    output p w (Gauge.age p w n)=some (0,true) := by
  have f : Gauge.age p w n=power p w (3*n)*(2*0+1) := by
    rw [unit,Gauge.age,Gong.release,e,body,Gauge.front,Nat.mul_one]
  rw [received p w _ _ _ f,show 3*n%3=0 by omega]
  rfl

theorem low (n : Nat) (v : Word) (e : flow p w n=false::v) :
    output p w (Gauge.age p w n)=some (0,false) := by
  have f : Gauge.age p w n=power p w (3*n)*(2*(1+2*body v)+1) := by
    rw [unit,Gauge.age,Gong.release,e,body,Gauge.front,Nat.mul_assoc]
    congr 1
    simp;omega
  rw [received p w _ _ _ f,show 3*n%3=0 by omega,decide_eq_false (by omega)]

theorem high (n : Nat) (v : Word) (e : flow p w n=true::v) :
    output p w (Gauge.age p w n)=some (2,decide (v=[])) := by
  have a : power p w (3*n+2)=power p w (3*n)*4 := by
    rw [power,power,rank,rank,←Nat.add_assoc,Nat.pow_add _ _ 2]
  have f : Gauge.age p w n=power p w (3*n+2)*(2*(body v/2)+1) := by
    rw [a,unit,Gauge.age,Gong.release,e,body,Gauge.front,twice,
      Nat.mul_assoc _ 2 4,Nat.mul_assoc _ (2*4)]
    congr 1
    simp;omega
  have b : body v/2=0 ↔ v=[] := by
    cases v with
    | nil => simp [body]
    | cons y ys => simp [body];omega
  rw [received p w _ _ _ f,show (3*n+2)%3=2 by omega,decide_eq_decide.mpr b]

theorem read (n : Nat) :
    decode (output p w (Gauge.age p w n))=(flow p w n).head? := by
  cases e : flow p w n with
  | nil => rw [exhausted p w n e];rfl
  | cons b v =>
    cases b
    · rw [low p w n v e];rfl
    rw [high p w n v e];rfl

theorem red (n : Nat) :
    output p w (Gauge.age p w n)=some (0,true) ↔ flow p w n=[] := by
  cases e : flow p w n with
  | nil => exact iff_of_true (exhausted p w n e) rfl
  | cons b v =>
    cases b
    · simp [low p w n v e]
    simp [high p w n v e]

theorem setup : output p w (Wake.seedTime p w)=some (0,true) := by
  have e : Wake.seedTime p w=power p w 0*(2*0+1) := by rw [base,Nat.mul_one]
  exact received p w _ 0 0 e

theorem setupEarly (g : w≠[]) : Wake.seedTime p w<Gauge.age p w 0 := by
  rw [Wake.seedTime,Nat.mul_comm,Gauge.age,Gong.release,show flow p w 0=w from rfl]
  change Gauge.scale p w*2<Gauge.scale p w*(body w+2)
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  cases w with
  | nil => contradiction
  | cons b v => rw [body];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
