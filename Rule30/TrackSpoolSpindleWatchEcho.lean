import Rule30.TrackSpoolSpindleWatchSource

/-!
The Reel decoder can use the wider pitch required by the waiting
register and its Forward belt. Pitch and number of repeated commands
are independent here. The readout covers the next write epoch too.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
open Pass (depth)
open Reel (Plan Mask echo middle prior generated atLane phaseZ ys advance start selectedGather)
open DoubleRelay.Bobbin
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

def fresh (P : Word) (x : Row) (n m i : Nat) :=
  ys (frame x (advance n (P.length+1))) (Reel.start (atLane P n m i) n (P.length+1)) (P.length+1)
def nextWrite (P : Word) (x : Row) (n m c : Nat) : Switch.Config P :=
  ⟨Weave.slot (phaseZ P x n m c),Reel.gather (fresh P x n m) 0 c⟩
def observe (P : Word) (x : Row) (n m c i : Nat) : Switch.Config P :=
  if i=2*n+3 then nextWrite P x n m c else prior P x n m c i

variable {P w : Word} {D : Plan} {x : Row} {n i k m : Nat} {f : Mask}

theorem selected (h : Reel.Bank x P (depth w) D w m) (l : w.length%2^(k+2)=2^k) :
    generated P (depth w) w=Track.Select P w k := by
  have q : (middle P x (depth w) m w.length).tape=Weave.input (generated P (depth w) w) := by
    change Reel.gather (Reel.highZ P x (depth w) m) 0 w.length=_
    rw [h.read,generated,Weave.input,List.flatMap_assoc]
    rfl
  rw [h.selected l] at q
  change Weave.input (Track.Select P w k)=_ at q
  exact (Switch.Command.recover _).symm.trans
    ((congrArg Switch.Command.unpack q.symm).trans (Switch.Command.recover _))

theorem reread (h : Reel.Bank x P n (echo P n f) w m) :
    (nextWrite P x n m w.length).tape=(generated P n w).flatMap output := by
  change Reel.gather (fresh P x n m) 0 w.length=_
  rw [generated,List.flatMap_assoc]
  apply selectedGather
  intro r b g
  rw [Nat.zero_add,fresh]
  have a := (h.get g).after
  have q := (Reel.Loaded.run (u:=(echo P n f).ops r) (v:=[]) (by rw [List.append_nil];exact a)).1
  rw [(echo P n f).size] at q
  exact q.trans (Reel.copyY ..)

theorem successor (h : Reel.Bank x P (depth w) (echo P (depth w) f) w m)
    (l : w.length%2^(k+2)=2^k) :
    let c := Switch.source P w
    let r := Burst.limit w+1
    nextWrite P x (depth w) m w.length=iterateSource CTS.next c (Code.elapsed c r) := by
  have q := reread h
  rw [selected h l] at q
  have e : (nextWrite P x (depth w) m w.length).phase=Weave.slot false :=
    congrArg (fun v : Switch.Config P => v.phase) (h.selected l)
  have t := Switch.epoch P w (k+2) true
  rw [Switch.round,Track.selected _ _ _ l,Bool.toNat_true] at t
  have r : Burst.limit w=2*(k+2) := by
    rw [Burst.limit,depth,Switch.Command.exactDepth l]
    omega
  dsimp only
  rw [Code.source,r,t]
  change _ = (⟨Weave.slot false,payload P (Track.Select P w k)⟩ : Switch.Config P)
  rw [Spindle.records,←q,←e]

theorem through (h : Reel.Bank x P (depth w) (echo P (depth w) f) w m)
    (l : w.length%2^(k+2)=2^k) (g : i≤Reel.limit w) :
    let c := Switch.source P w
    observe P x (depth w) m w.length i=iterateSource CTS.next c (Code.elapsed c i) := by
  have e : Reel.limit w=2*depth w+3 := rfl
  dsimp only
  rw [observe,←e]
  split
  · subst i
    exact successor h l
  have r := Nat.mod_le w.length (2^(k+2))
  rw [l] at r
  exact h.through (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) r) (by unfold Reel.limit at *;omega)

end Rule30.TrackSpool.Spindle.Watch
