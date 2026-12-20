import Rule30.TrackSpoolSpindleReelProject

/-! The pre-continuation history agrees with the full eight-rule command. -/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile.Ivy.Fifo (Word)
open Pass (depth)
open DoubleRelay.Bobbin
set_option maxHeartbeats 4500000
set_option maxRecDepth 3500

def middle (P : Word) (x : Row) (n m c : Nat) : Switch.Config P :=
  ⟨Weave.slot (phaseZ P x n m c),gather (highZ P x n m) 0 c⟩

def prior (P : Word) (x : Row) (n m c i : Nat) : Switch.Config P :=
  if i=2*n+2 then middle P x n m c else
  if i=2*n+1 then ⟨Weave.slot (phaseY P x n m n c),gather (highY P x n m) 0 c⟩ else
  if i%2=0 then ⟨Weave.slot (phaseX P x n m (i/2) c),gather (lowX P x n m (i/2)) 0 c⟩
  else ⟨Weave.slot (phaseY P x n m (i/2) c),gather (lowY P x n m (i/2)) 0 c⟩

variable {P w : Word} {D : Plan} {x : Row} {n i k : Nat}

theorem Bank.exit (h : Bank x P n D w) :
    middle P x n D.width w.length=Burst.highZ P (Burst.row P n w) n w.length := by
  have t := (Burst.mounted P n w).1
  rw [middle,Burst.highZ,h.zPhase,h.read,t.read]

theorem Bank.agrees (h : Bank x P n D w) (l : i≤2*n+2) :
    prior P x n D.width w.length i=Burst.observe P (Burst.row P n w) n w.length i := by
  have t := (Burst.mounted P n w).1
  rw [prior,Burst.observe]
  split
  · exact h.exit
  split
  · rw [Burst.highY,h.yPhase (Nat.le_refl _),h.write,t.write]
  split
  · have q : i/2≤n := by omega
    rw [Burst.lowX,h.xPhase q,h.bytes q,t.bytes q]
  have q : i/2<n := by omega
  rw [Burst.lowY,h.yPhase (Nat.le_of_lt q),h.records q,t.records q]

theorem Bank.through (h : Bank x P (depth w) D w) (l : 0<w.length) (u : i≤Burst.limit w) :
    let c := Switch.source P w
    prior P x (depth w) D.width w.length i=iterateSource CTS.next c (Code.elapsed c i) :=
  (h.agrees u).trans (Burst.through P l u)

theorem Bank.selected (h : Bank x P (depth w) D w) (l : w.length%2^(k+2)=2^k) :
    middle P x (depth w) D.width w.length=Switch.source P (Track.Select P w k) :=
  h.exit.trans (Burst.selected P w k l)

end Rule30.TrackSpool.Spindle.Reel
