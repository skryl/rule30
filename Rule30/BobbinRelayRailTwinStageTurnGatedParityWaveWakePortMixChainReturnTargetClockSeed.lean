import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockMask

/-!
Capture the loaded nine lanes without constraining the next eighteen.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def seed : List Bool → Mask
  | [] => ⟨0,0⟩
  | b::l => cons b (seed l)

def initial (b w : Bool) := seed [true,true,false,b,true,b,b,false,w]

theorem prefixFits (x : Row) (o d : Int) (t n m : Nat) :
    Fits x o d t (n+m) (seed (strip x o t n d)) := by
  induction n generalizing d with
  | zero =>
    intro i l
    simp [strip,seed,accepts]
  | succ n ih =>
    rw [Nat.succ_add,strip,seed]
    have e := raised (ih (d+1)) (b:=rail x o t d)
      (by rw [show d+1-1=d by omega])
    rw [show d+1-1=d by omega] at e
    exact e

variable {x : Row} {o d : Int} {t n : Nat} {b w : Bool} {a : Mask} {f : Feed}

theorem beginAt (h : cells x o d t=loaded b w) :
    Fits x o d t 27 (initial b w) := by
  have p := prefixFits x o d t 9 18
  simp only [cells,block,loaded,home,Rack.mk.injEq,Block.mk.injEq] at h
  obtain ⟨⟨l,m,n,j⟩,⟨c,e,f,g⟩,i⟩ := h
  simp only [strip] at p
  rw [show d+1+1=d+2 by omega,show d+2+1=d+3 by omega,
    show d+3+1=d+4 by omega,show d+4+1+1=d+4+2 by omega,
    show d+4+2+1=d+4+3 by omega,show d+4+3+1=d+8 by omega,l,m,n,j,c,e,f,g,i] at p
  exact p

def deliver (a : Mask) (f : Feed) : Nat → Mask
  | 0 => a
  | j+1 => feed (deliver a f j) (f j)

theorem driven (h : Fits x o d t 27 a) (g : Delivers x o d t f n) :
    Fits x o d (t+n) 27 (deliver a f n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have p := advance (ih (fun i l => g i (by omega)))
    rw [g n (by omega)] at p
    exact p

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
