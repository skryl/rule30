import Rule30.ForwardLoomRecallDeep

/-! The first stored difference can be necessary in both
directions even with other differences farther to the east. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched.Control

structure Gate (x y r j : Nat) : Prop where
  same : x%2^j=y%2^j
  pin : x.testBit j≠y.testBit j
  valid : check x y r=true
  direct : Probe.extra x y r=false
  changed : check x (toggle x j) r=true
  sameTime : Probe.extra x (toggle x j) r=false
  closed : ∃u,r<u ∧ check x (toggle y j) u=true

variable {x y r j : Nat} (g : Gate x y r j)
include g

theorem Gate.swap :
    firstGap (reverseAt (Probe.source x y r) j) (2*r) ∧
    ¬doubleLow (reverseAt (Probe.second x y r) j) := by
  have t : Probe.west x y r=Probe.west x (toggle x j) r := by
    rw [Probe.west,g.direct,Probe.west,g.sameTime]
  constructor
  · have l := (checked g.changed).signal.2.1
    rw [Probe.stop,g.sameTime,Bool.toNat_false,Nat.add_zero] at l
    rw [Probe.source,change,t]
    exact l
  rw [Probe.second,change]
  obtain ⟨u,l,z⟩ := g.closed
  have w := (checked z).1
  have p := late (checked g.valid) g.direct (z:=toggle y j) (fun i h => w i (by omega))
  rintro ⟨t,a,b⟩
  exact (checked g.valid).signal.1 ⟨t,(p t).symm.trans a,(p _).symm.trans b⟩

omit g
def Open (a d k r j : Nat) := Gate (readKey a d k true) (readKey a d k false) r j

theorem held (a d k r : Nat) (b : Bool) :
    Travel (board a d k r b) (startTime a d k) (build (checkRail a d k r) (readKey a d k b)) := by
  have h := readyAt (full a d b) k (checkRail a d k r)
  rw [release,counts] at h
  exact h

variable {a d k : Nat} (o : Open a d k r j)
include o

theorem stored :
    let X := run (board a d k r true) (startTime a d k)
    let Y := run (board a d k r false) (startTime a d k)
    LeftOf X Y j ∧ X (1+↑j)≠Y (1+↑j) ∧
    firstGap (reverseAt X j) (2*r) ∧ ¬doubleLow (reverseAt Y j) := by
  have e := erased (full a d true) (full a d false) (k:=k) (s:=j) o.same (checkRail a d k r)
  rw [release,release,counts,counts] at e
  dsimp only
  refine ⟨e,?_⟩
  rw [(held _ _ _ _ true).eq,(held _ _ _ _ false).eq,right,right]
  exact ⟨o.pin,Gate.swap o⟩

end Rule30.ForwardLoom.Recall
