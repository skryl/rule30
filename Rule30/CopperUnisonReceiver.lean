import Rule30.CopperUnisonVeto

/-! A separate one-bit diagnostic at the late contact toggles the entire subsequent stationary verdict on either branch. -/
namespace Rule30.Copper.Unison
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def reset (q : Socket) (u : Word) :=
  Copper.flip (run (Chant.board q u) q.tick) (Chant.port q)

theorem panel (q : Socket) (u : Word) :
    Chant.Plate (reset q u) (41*↑(Chant.links q)) := by
  have p := Chant.ready q u
  have r : Chant.base q+41*↑(Chant.links q)=Chant.stationAt q := by
    unfold Chant.base;omega
  constructor
  · intro i
    rw [reset,Copper.flip,if_neg (by unfold Chant.port;omega),Chant.board,translate,
      show Chant.base q+(41*↑(Chant.links q)-↑i)=Chant.stationAt q-↑i by omega]
    exact p.1 i
  intro i h
  rw [reset,Copper.flip,if_neg (by unfold Chant.port;omega),Chant.board,translate,
    show Chant.base q+(41*↑(Chant.links q)+1+↑i)=Chant.stationAt q+1+↑i by omega]
  exact p.2 i h

theorem opposite (q : Socket) (u : Word) :
    step (reset q u) (41*↑(Chant.links q)+31)=
      run (Chant.board q u) q.tick (Chant.port q) := by
  rw [(panel q u).tick.2,reset,Copper.flip,
    if_pos (show 41*↑(Chant.links q)+32=Chant.port q by unfold Chant.port;omega),Bool.not_not,
    show 41*↑(Chant.links q)+32=Chant.port q by unfold Chant.port;omega]

theorem receiver (q : Socket) (u : Word) :
    Watched.alarm.eventually (reset q u) ↔ run (Chant.board q u) q.tick (Chant.port q)=false := by
  let y := reset q u
  let d : Int := 41*↑(Chant.links q)
  have z : d-41*↑(Chant.links q)=0 := by unfold d;omega
  have p := panel q u
  have r := opposite q u
  constructor
  · rintro ⟨t,h⟩
    rw [atZero,←z] at h
    cases t with
    | zero =>
      obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero
        (show Chant.links q≠0 by unfold Chant.links;omega)
      change hit y (d-41*↑(Chant.links q)) at h
      rw [e] at h
      exact False.elim (p.1.far k h)
    | succ t =>
      have a : hit (run (step y) t) (d-41*↑(Chant.links q)) := by
        rw [show t+1=1+t by omega,run_add] at h
        exact h
      exact Bool.eq_false_iff.mpr (fun g => (p.tick.1.block (r.trans g)).1 _ _ a)
  intro f
  have h := (p.tick.1.send (r.trans f) (Chant.links q)).1.1
  refine ⟨1+(72+129*Chant.links q),?_⟩
  rw [atZero,←z,run_add]
  exact h

variable (P : Word) (n : Nat)

theorem flipped (b : Bool) :
    Watched.alarm.eventually (reset (rig P n) (tape b)) ↔ b=false := by
  rw [receiver]
  have h := contact P n b
  dsimp only [row] at h
  rw [h]

end Rule30.Copper.Unison
