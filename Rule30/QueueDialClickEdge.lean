import Rule30.QueueDialIntervalResult
import Rule30.CenterEdge

/-! At a moving ray reached by the leading edge of a reference clock, a short descent always supplies the second independent switch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open Center.Reverse (word)
open Flare.Focus (aged location)
set_option Elab.async false

def chose (f : Nat → Bool) :=
  if f 1 then 2 else if !(f 3) then 3 else if !(f 4) then 4 else 5

abbrev Good (f : Nat → Bool) :=
  f 0=true ∧ f (chose f-1)=true ∧ f (chose f)=false

private def sample (v j t : Nat) := (Packet.evolve v t).testBit j
private theorem table : ∀a : Bool,∀i : Fin 2,∀r : Fin 16,
    Good (sample ((if a then 19 else 123)+256*r.val) i.val) := by decide +kernel

theorem limits (f : Nat → Bool) : 2≤chose f ∧ chose f≤5 := by
  unfold chose;split <;> first | decide | split <;> first | decide | split <;> decide

theorem action (x : Row) (i : Int) (h : Center.Mark x i) (j : Nat) (e : j≤1) :
    Good (fun t => frame x t (i+↑j)) := by
  let v := Center.Reverse.word x i 12
  have m : v%256=Center.Reverse.word x i 8 := by
    have a := Center.Reverse.crop x i 11
    have b := Center.Reverse.crop x i 10
    have c := Center.Reverse.crop x i 9
    have d := Center.Reverse.crop x i 8
    rw [←d,←c,←b,←a,Nat.mod_mod_of_dvd _ (by decide : 2^10∣2^11),
      Nat.mod_mod_of_dvd _ (by decide : 2^9∣2^10),Nat.mod_mod_of_dvd _ (by decide : 2^8∣2^9)]
  have w := Center.Reverse.short x i 12
  obtain ⟨b,u⟩ : ∃b : Bool,v=(if b then 19 else 123)+256*(v/256) := by
    rcases h with l|l
    · exact ⟨true,by simp;omega⟩
    exact ⟨false,by simp;omega⟩
  have y : Good (sample v j) := by
    have z := table b ⟨j,by omega⟩ ⟨v/256,by unfold v;omega⟩
    rw [u];exact z
  have same (t : Nat) (l : t≤5) : frame x t (i+↑j)=sample v j t := by
    have z : Packet.Has x i 12 v := fun _ k => Center.word_bit _ _ k
    rw [frame,Int.add_right_comm]
    exact (z.after t (m:=2) (by omega) j (by omega)).symm
  have q : chose (fun t => frame x t (i+↑j))=chose (sample v j) := by
    simp only [chose,same 1 (by decide),same 3 (by decide),same 4 (by decide)]
  have l := limits (sample v j)
  simp only [Good,q,same 0 (by decide),same (chose (sample v j)-1) (by omega),
    same (chose (sample v j)) (by omega)]
  exact y

theorem mature (x : Row) (a : Center.Edge x 0) (t : Nat) (l : 8≤t) :
    Center.Mark (run x t) (0-↑t) := by
  have b := a.after (t-8)
  have d := Center.marker (x:=run x (t-8)) (b:=0-↑(t-8:Nat)) (i:=0-↑t-2) (by
    intro j r
    have e := b.after j
    exact ⟨by omega,e.1,fun i _ g => e.2 _ g⟩)
  rw [←run_add,Nat.sub_add_cancel l,show (0:Int)-↑(t-8:Nat)-8=0-↑t by omega] at d
  exact d

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
