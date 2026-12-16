import Rule30.CouplerBadgeTiming

/-! The same fixed column reads the input and then tests the
first anomaly. Its input identification works even at unselected
eastern sites and across all frame phases. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)
open Current (stamp hops Hear carried stopped date Range)
open Surge (rank scale)
open Beacon (Fires)

def Trial (x : Row) (s : Int) (w : Word) (d : Nat) :=
  ∃t,Wake x s t ∧ Fits (run x t) s w ∧ Hear (run x (t+d)) s

variable (P u : Word) (j n : Nat)

theorem authentic {s : Int} {w : Word} {d : Nat}
    (h : tip (prog P) u≤s)
    (v : Trial ((code (prog P)).row u) s w d) : w=u := by
  obtain ⟨t,z,f,_⟩ := v
  exact (all (prog P) u s h w).mp ⟨t,z,f⟩

theorem received (h : 67≤j) (w : Word) :
    Trial ((code (prog P)).row u) (station P u j n) w (lag P j u) ↔
      w=u ∧ Heard P u j n 0 := by
  let d := time P u j n-lag P j u
  have r := ready P j u n h
  have v := crossing P j u n
  have e : tip (prog P) u+↑d=station P u j n := by unfold d;omega
  have a := wake (begins (prog P) u) d
  have g := later (begins (prog P) u) d
  rw [e] at a g
  have z : d+lag P j u=time P u j n := by unfold d;omega
  rw [Heard,run,line]
  constructor
  · rintro ⟨t,y,b,c⟩
    rw [Chorus.unique y a] at b c
    rw [z,installed] at c
    exact ⟨(matchesAt g w).mp b,c⟩
  rintro ⟨b,c⟩
  refine ⟨d,a,(matchesAt g w).mpr b,?_⟩
  rw [z,installed]
  exact c

open Weave.Counter (Program)
open Surge (selected)

variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem fixed (w : Word) (N : Nat) :
    let P := Track.Twin.Fixed.P
    let u := Beacon.raw p z
    let x := (code (prog P)).row u
    (∃i n,N≤n ∧ selected u i ∧
      Trial x (station P u (Surge.index i) n) w (lag P (Surge.index i) u)) ↔
        Halts (Two.step p) (Two.stopped p) z ∧ w=u := by
  dsimp only
  constructor
  · rintro ⟨i,n,_,g,a⟩
    have l : 67≤Surge.index i := by unfold Surge.index;omega
    obtain ⟨r,e⟩ := (received _ _ _ _ l _).mp a
    exact ⟨Classical.byContradiction (fun d =>
      silence (Surge.silent p z d i g).1 l n _ (Nat.zero_le _) e),r⟩
  rintro ⟨d,rfl⟩
  obtain ⟨i,g,f⟩ := Surge.sender p z d
  have l : 67≤Surge.index i := by unfold Surge.index;omega
  obtain ⟨n,b,_,r⟩ := defer f.fires l N
  exact ⟨i,n,b,g,(received _ _ _ _ l _).mpr ⟨rfl,r.2 _ (Nat.zero_le _)⟩⟩

end Rule30.Coupler.Badge
