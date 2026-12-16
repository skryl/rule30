import Rule30.DoubleRelayBobbinTrackSoloMoorTrial

/-! After arbitrary silence, one fixed column's first high starts a 33-tick wait. The single incoming bit is the literal earlier emitted value on both members of the fixture, and the physical single-site intervention reverses both verdicts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

namespace Trial
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open Locator.Probe (beginAt begin_iff)

theorem aperture : data p 2=33 := by
  rw [data,date,tick,g,Queue.Diagonal.date,show 3*2+1=7 by rfl,tap]
  rfl

def residue (b : Bool) := if b then 204 else 206

set_option maxHeartbeats 3500000 in
private theorem cells (b : Bool) :
    Ruler.frame ((Queue.panel p).stream (residue b)) 33 (-28)=b := by
  have r : ∀z t,Ray.walk 0x3d0000000 t=z →
      Ruler.frame (Origin.core p) t (-28)=(z:Nat).testBit 0 := by
    intro z t h
    have a := core.run t 0
    rwa [h,Int.natCast_zero,Int.add_zero] at a
  rw [(Queue.panel p).fromSeed,←Ruler.add,P]
  cases b
  · exact r 0x3b2279428 52770
      (Queue.Fast.Film.verify (w:=34) (n:=16) (by decide +kernel))
  exact r 0x3b227e76d 52258
    (Queue.Fast.Film.verify (w:=34) (n:=16) (by decide +kernel))

/-- The first generated contrast is literally a raw stationary 1/0.
No reference clock, tag execution or age calculation is used to test it. -/
theorem raw (b : Bool) :
    column (x b) (silence b+33)=b := by
  have l : Queue.launch 0 (input b)+delay shared (input b)=residue b+2^8*15 := by
    cases b <;> decide +kernel
  have z : (Queue.panel p).tap 8< -28 := by
    rw [←tap]
    exact (Queue.panel p).decreasing (by decide)
  have e : Ruler.frame ((Queue.panel p).stream (residue b+2^8*15)) 33 (-28)=b := by
    apply Eq.trans _ (cells b)
    exact Ruler.same (fun i h => (Queue.panel p).periodic _ _ _ i (by omega)) _ _ (Int.le_refl _)
  rw [←(timings b).1,column,run_add,x,board,release,Drift.stream,l]
  have y : seat (east p) ((Queue.panel p).stream (residue b+2^8*15))=
      Origin.place ((Queue.panel p).stream (residue b+2^8*15)) (-↑(east p)) := rfl
  rw [y,Origin.evolve,Origin.place,g]
  exact e

def alarm (C : Column) (B : Nat) :=
  decide (33≤B) && beginAt C (B-33) && C B

theorem alarm_iff {C : Column} {r : Nat} (a : beginAt C r=true) (B : Nat) :
    alarm C B=true ↔ B=r+33 ∧ C B=true := by
  simp only [alarm,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_left' ⟨fun h => ?_,fun h => ?_⟩
  · have := first h.2 a
    omega
  exact ⟨by omega,by rwa [show B-33=r by omega]⟩

def modified (b : Bool) : Column :=
  fun t => Drift.change (x b) (emits b) (silence b+33) t 0

theorem before (b : Bool) : emits b<silence b+33 := by cases b <;> decide

theorem head (b : Bool) :
    (Retry.tape p (input b) 2).head?=some (!b) ∧
    run (x b) (emits b) (↑(emits b)-↑(silence b+33:Nat))=b := by
  have r := source p shared (input b) 2
  dsimp only [arrival] at r
  rw [(timings b).1,aperture,(timings b).2] at r
  have g : (Retry.tape p (input b) 2).head?=some (!b) := by cases b <;> rfl
  rw [g] at r
  exact ⟨g,Bool.eq_iff_iff.mpr (by
    change run (board p shared (input b)) (emits b) _=true ↔ b=true
    cases b <;> simp_all)⟩

theorem pulse (b : Bool) : beginAt (column (x b)) (silence b)=true := by
  have q := (armed (p:=p) (u:=shared) (w:=input b) (s:=0) (Nat.zero_le _)).1
  rw [Nat.sub_zero,run,(timings b).1] at q
  exact q

theorem contact (b : Bool) :
    (∀j<silence b+33,modified b j=column (x b) j) ∧
      modified b (silence b+33)=(!b) := by
  obtain ⟨u,v⟩ := Drift.reaches (x b) (Nat.le_of_lt (before b))
  exact ⟨u,(Bool.eq_not_of_ne v).trans (congrArg (!·) (raw b))⟩

theorem exact (b : Bool) (B : Nat) :
    (alarm (column (x b)) B=true ↔ B=silence b+33 ∧ b=true) ∧
    (alarm (modified b) B=true ↔ B=silence b+33 ∧ b=false) := by
  have e := (contact b).1
  have g := begin_iff.mp (pulse b)
  have z : beginAt (modified b) (silence b)=true :=
    begin_iff.mpr ⟨(e _ (by omega)).trans g.1,fun j l => (e j (by omega)).trans (g.2 j l)⟩
  rw [alarm_iff (pulse b),alarm_iff z]
  exact ⟨and_congr_right (fun l => by rw [l,raw]),
    and_congr_right (fun l => by rw [l,(contact b).2,Bool.not_eq_true'])⟩

end Trial

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo
