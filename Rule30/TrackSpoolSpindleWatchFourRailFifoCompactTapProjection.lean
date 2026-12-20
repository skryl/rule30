import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapBoard

/-!
The finite external projection after relocating a lane. The read
times, record order and tests are unchanged. The selected packet
and its descendants are sampled from the western edge.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
open Ruler (frame)
open DoubleRelay.Bobbin
open Reel (gather)
set_option maxHeartbeats 310000
set_option maxRecDepth 4800

def locate (P : Word) (r m a k i : Nat) := axis (port P r m a i) k
def lowX (P : Word) (x : Row) (r m a k i : Nat) :=
  Pass.readX (frame x (14*k)) (locate P r m a k i)
def lowY (P : Word) (x : Row) (r m a k i : Nat) :=
  Pass.readY (frame x (14*k+7)) (locate P r m a k i-14)
def highY (P : Word) (x : Row) (r m a i : Nat) :=
  Burst.Ytape (frame x (14*r)) (locate P r m a r i) P.length
def highZ (P : Word) (x : Row) (r m a i : Nat) :=
  Burst.Ztape (frame x (14*r)) (locate P r m a r i) P.length
def phaseX (P : Word) (x : Row) (r m a k i : Nat) :=
  !frame x (14*k) (locate P r m a k i+7)
def phaseY (P : Word) (x : Row) (r m a k i : Nat) :=
  !frame x (14*k+7) (locate P r m a k i-14+9)
def phaseZ (P : Word) (x : Row) (r m a i : Nat) :=
  !frame x (14*r+17) (locate P r m a r (i+Burst.padding r)-27+7)
def prior (P : Word) (x : Row) (r m a c i : Nat) : Switch.Config P :=
  if i=2*r+2 then ⟨Weave.slot (phaseZ P x r m a c),gather (highZ P x r m a) 0 c⟩
  else if i=2*r+1 then ⟨Weave.slot (phaseY P x r m a r c),gather (highY P x r m a) 0 c⟩
  else if i%2=0 then
    ⟨Weave.slot (phaseX P x r m a (i/2) c),gather (lowX P x r m a (i/2)) 0 c⟩
  else ⟨Weave.slot (phaseY P x r m a (i/2) c),gather (lowY P x r m a (i/2)) 0 c⟩

variable {x : Row} {P w : Word} {r i k a : Nat} {D : Reel.Plan}

theorem Bank.bytes (h : Bank x P r D a w) (l : k≤r) :
    gather (lowX P x r D.width a k) 0 w.length=(Pass.retained k 0 w).flatMap Spindle.input := by
  apply Reel.retainedGather
  intro t b g
  rw [Nat.zero_add]
  exact ((h.get g).original.run l).1.read

theorem Bank.records (h : Bank x P r D a w) (l : k<r) :
    gather (lowY P x r D.width a k) 0 w.length=(Pass.retained k 0 w).flatMap Spindle.output := by
  apply Reel.retainedGather
  intro t b g
  rw [Nat.zero_add]
  exact ((h.get g).original.lowY l).read

theorem Bank.write (h : Bank x P r D a w) :
    gather (highY P x r D.width a) 0 w.length=(Pass.retained r 0 w).flatMap (Burst.capture P) := by
  apply Reel.retainedGather
  intro t b g
  rw [Nat.zero_add]
  exact (h.get g).original.high.1

theorem Bank.read (h : Bank x P r D a w) :
    gather (highZ P x r D.width a) 0 w.length=(Burst.took r 0 w).flatMap (Burst.result P) := by
  apply Reel.selectedGather
  intro t b g
  rw [Nat.zero_add]
  exact (h.get g).original.high.2

theorem Bank.xPhase (h : Bank x P r D a w) (l : k≤r) :
    phaseX P x r D.width a k w.length=Burst.phaseX P (Burst.row P r w) r k w.length := by
  have e := ((h.spare (Nat.zero_le _)).original.run l).1 7 (by decide)
  have y := ((Burst.firstLane P r w).run l).1 7 (by decide)
  exact congrArg Bool.not (e.trans y.symm)

theorem Bank.yPhase (h : Bank x P r D a w) (l : k≤r) :
    phaseY P x r D.width a k w.length=Burst.phaseY P (Burst.row P r w) r k w.length := by
  by_cases q : k<r
  · have e := ((h.spare (Nat.zero_le _)).original.lowY q) 9 (by decide)
    have y := ((Burst.firstLane P r w).lowY q) 9 (by decide)
    exact congrArg Bool.not (e.trans y.symm)
  have e := (h.spare (Nat.zero_le _)).original.start
  have y := (Burst.firstLane P r w).start
  rw [Burst.program] at e y
  have g := (Burst.runPart (c:=none) e.1 e.2).1 9 (by decide)
  have t := (Burst.runPart (c:=none) y.1 y.2).1 9 (by decide)
  rw [←Ruler.add] at g t
  rw [show k=r by omega]
  exact congrArg Bool.not (g.trans t.symm)

theorem Bank.zPhase (h : Bank x P r D a w) :
    phaseZ P x r D.width a w.length=Burst.phaseZ P (Burst.row P r w) r w.length := by
  have e := (h.spare (Nat.le_refl _)).original.start
  have y := ((Burst.mounted P r w).2.1 _ (Nat.le_refl _)).start
  rw [Burst.program] at e y
  have g := (Burst.runPart (c:=none) e.1 e.2).2.1 7 (by decide)
  have t := (Burst.runPart (c:=none) y.1 y.2).2.1 7 (by decide)
  rw [←Ruler.add] at g t
  exact congrArg Bool.not (g.trans t.symm)

theorem Bank.agrees (h : Bank x P r D a w) (l : i≤2*r+2) :
    prior P x r D.width a w.length i=Burst.observe P (Burst.row P r w) r w.length i := by
  have t := (Burst.mounted P r w).1
  rw [prior,Burst.observe]
  split
  · rw [Burst.highZ,h.zPhase,h.read,t.read]
  split
  · rw [Burst.highY,h.yPhase (Nat.le_refl _),h.write,t.write]
  split
  · have q : i/2≤r := by omega
    rw [Burst.lowX,h.xPhase q,h.bytes q,t.bytes q]
  have q : i/2<r := by omega
  rw [Burst.lowY,h.yPhase (Nat.le_of_lt q),h.records q,t.records q]

def echoY (P : Word) (x : Row) (r a i : Nat) :=
  Reel.ys (frame x (Reel.advance r (P.length+1)))
    (Reel.start (port P r (P.length+1) a i) r (P.length+1)) (P.length+1)

def observe (P : Word) (x : Row) (r a c i : Nat) : Switch.Config P :=
  if i=2*r+3 then
    ⟨Weave.slot (phaseZ P x r (P.length+1) a c),gather (echoY P x r a) 0 c⟩
  else prior P x r (P.length+1) a c i

variable {f : Reel.Mask}

theorem Bank.fresh (h : Bank x P r (Reel.echo P r f) a w) :
    gather (echoY P x r a) 0 w.length=(Reel.generated P r w).flatMap Spindle.output := by
  rw [Reel.generated,List.flatMap_assoc]
  apply Reel.selectedGather
  intro t b g
  rw [Nat.zero_add,echoY]
  have e := (h.get g).after
  have y := (Reel.Loaded.run (u:=(Reel.echo P r f).ops t) (v:=[]) (by rw [List.append_nil];exact e)).1
  rw [(Reel.echo P r f).size] at y
  exact y.trans (Reel.copyY ..)

theorem Bank.same (h : Bank x P r (Reel.echo P r f) a w) (l : i≤2*r+3) :
    observe P x r a w.length i=
      Reel.observe P (Reel.board P r (Reel.echo P r f) w) r w.length i := by
  have t := Reel.installed P w r (Reel.echo P r f)
  rw [observe,Reel.observe]
  split
  · have s := h.zPhase
    have v := t.zPhase
    have q := t.reread
    rw [show (Reel.echo P r f).width=P.length+1 by rfl] at s v
    rw [Reel.echoed] at q ⊢
    rw [s,v,h.fresh]
    exact congrArg (fun z => (⟨_,z⟩ : Switch.Config P)) q.symm
  have u : i≤2*r+2 := by omega
  exact (h.agrees u).trans (t.agrees u).symm

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
