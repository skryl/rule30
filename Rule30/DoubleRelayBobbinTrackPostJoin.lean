import Rule30.DoubleRelayBobbinTrackPostLine
import Rule30.TrackChimeCourierRetry

/-! An actual source sample, followed on the same orbit by the first
Trio update. Only the first event has the source interpretation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post
open TrackChime
open TrackChime.Courier
set_option Elab.async false

variable (x : Row) (t k : Nat)

def program (k : Nat) := prepare 391 k TrioStart.west
def board := mount x t k (program k)
def read := run (board x t k) t
def reverse := Quiet.Beam.veto (board x t k) t (here k)

theorem input : TrioStart.payload (read x t k) k=run x t (here k) := raw ..
theorem inverted : TrioStart.payload (reverse x t k) k= !run x t (here k) := by
  change reverse x t k (here k)=_
  rw [reverse,Quiet.Beam.veto,if_pos rfl,board,raw]

theorem startTrio : TrioStart.Launched (read x t k) k := by
  rw [TrioStart.Launched,input]
  exact launched ..

theorem change : TrioStart.Launched (reverse x t k) k := by
  rw [TrioStart.Launched,inverted]
  exact toggle ..

theorem transfer :
    let b := run x t (here k)
    run (board x t k) (t+73400320*k) 164=b ∧
    run (reverse x t k) (73400320*k) 164= !b ∧
    TrioStart.events (read x t k) k 0=b ∧ TrioStart.events (reverse x t k) k 0= !b := by
  have a := (window (restored (x:=board x t k) (t:=t) (k:=k)
    (y:=TrioStart.west) (startTrio x t k))).2.2.2.2
  have p := (window (restored (x:=reverse x t k) (t:=0)
    (k:=k) (y:=TrioStart.west) (change x t k))).2.2.2.2
  rw [input] at a
  rw [inverted,Nat.zero_add] at p
  exact ⟨a,p,input x t k,inverted x t k⟩

theorem loaded :
    let b := run x t (here k)
    TrioStart.state (read x t k) k 0=(if b then 1 else 0) ∧
    TrioStart.state (reverse x t k) k 0=(if b then 0 else 1) := by
  dsimp only
  rw [TrioStart.state,TrioStart.state,input,inverted]
  cases run x t (here k) <;> decide +kernel

theorem trioShift (s : Nat) : TrioStart.alarm x (t+s) ↔ TrioStart.alarm (run x t) s := by
  rw [TrioStart.alarm,TrioStart.alarm,Sink.broken,Sink.broken]
  simp only [Nat.add_assoc]
  rw [TagRelay.Apex.Beacon.Long.shift]
  simp only [run_add x t]

theorem trioRepeat {z : Row} (g : TrioStart.Launched z k) :
    repeats TrioStart.alarm z ↔ TrioStart.fired z k := by
  constructor
  · intro h
    obtain ⟨_,_,a⟩ := h 0
    exact TrioStart.sound g a
  intro h c
  obtain ⟨m,d⟩ := (TrioStart.forever g).mpr h
  exact ⟨_,show c≤TrioStart.epoch k+1048576*(m+c) by omega,d (m+c) (by omega)⟩

theorem latch :
    let z := board x t k
    let q := TrioStart.fired (run z t) k
    (repeats TrioStart.alarm z ↔ q) ∧ ((∃s,TrioStart.alarm z (t+s)) ↔ q) ∧
    (repeats TrioStart.alarm (reverse x t k) ↔ TrioStart.fired (reverse x t k) k) := by
  intro z q
  rw [later t (trioShift z t)]
  refine ⟨trioRepeat k (startTrio x t k),?_,trioRepeat k (change x t k)⟩
  simp only [trioShift]
  exact TrioStart.exact (startTrio x t k)

end Rule30.DoubleRelay.Bobbin.Track.Post
