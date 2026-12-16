import Rule30.CopperTrillPulse

/-! All moving heads and the periodic listener coexist on this row. Each supplied literal is copied independently of the other two. No command trajectory is used by the encoder. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

def mount (h : Nat) (w : Word) (n : Nat) : Layout :=
  (wheel (copies h w) n).installOn (Track.Latch.source P) (Weave.input w)

variable {h : Nat} {w : Word} {u : Pins}

theorem shared (g : Input h u w) (n : Nat) : Coda.Concurrent (mount h w n) := by
  intro k
  apply Layout.reads
  intro i _
  exact Track.Latch.forever P (false,w) (nonempty g) i

theorem physical (g : Input h u w) (n j : Nat) :
    (mount h w n).pin j=true ↔ Track.High (Track.Latch.initial P w) j := by
  rw [Layout.direct]
  change (iterateSource CTS.next (Track.Latch.initial P w) j).tape.headD true=true ↔ _
  have r : (iterateSource CTS.next (Track.Latch.initial P w) j).tape≠[] :=
    Track.Latch.forever P (false,w) (nonempty g) j
  rw [Track.High]
  cases a : (iterateSource CTS.next (Track.Latch.initial P w) j).tape with
  | nil => contradiction
  | cons b y => simp

theorem triple (g : Input h u w) (n j : Nat) :
    Track.Latch.Alarm (mount h w n).pin j ↔ Track.Triple (Track.Latch.initial P w) j := by
  rw [Track.Latch.Alarm,physical g,physical g,physical g]
  rfl

theorem mounted (g : Input h u w) (n : Nat) :
    (mount h w n).row=board u n (Coda.rail (Track.Latch.source P) (Weave.input w)) := by
  rw [mount,literal g]
  rfl

theorem all (g : Input h u w) (n t : Nat) :
    report (mount h w n).row t ↔ even u=true ∧ ∃i,t=offset n+cycle*i := by
  rw [mounted g,timing]

theorem compares (g : Input h u w) (n t : Nat) :
    report (mount h w n).row t ↔
      ∃j,Track.Latch.Alarm (mount h w n).pin (begin h+j) ∧ t=offset n+period*j := by
  rw [all g]
  constructor
  · rintro ⟨a,i,rfl⟩
    exact ⟨40*i,(triple g _ _).mpr ((recurrent g _).mpr ⟨a,by omega⟩),
      by unfold cycle period;omega⟩
  rintro ⟨j,a,rfl⟩
  obtain ⟨b,r⟩ := (recurrent g j).mp ((triple g _ _).mp a)
  exact ⟨b,j/40,by unfold cycle period;omega⟩

theorem faithful (g : Input h u w) (n : Nat) :
    (∃t,report (mount h w n).row t) ↔ ∃j,Track.Latch.Alarm (mount h w n).pin j := by
  rw [show (∃j,Track.Latch.Alarm (mount h w n).pin j) ↔
      ∃j,Track.Triple (Track.Latch.initial P w) j from exists_congr (triple g n),choice g]
  exact ⟨fun ⟨t,v⟩ => ((all g n t).mp v).1,
    fun z => ⟨offset n,(all g n _).mpr ⟨z,0,rfl⟩⟩⟩

theorem aligned (g : Input h u w) (t : Nat) :
    let n := begin h-1
    report (mount h w n).row t ↔
      ∃j,begin h≤j ∧ Track.Latch.Alarm (mount h w n).pin j ∧ t=moment (j+2) := by
  dsimp only
  rw [compares g]
  have l : 0<begin h := by unfold begin;omega
  constructor
  · rintro ⟨j,r,rfl⟩
    exact ⟨begin h+j,by omega,r,by unfold offset moment period;omega⟩
  rintro ⟨j,r,d,rfl⟩
  exact ⟨j-begin h,by rw [Nat.add_sub_of_le r];exact d,by unfold offset moment period;omega⟩

end Rule30.Copper.Trill
