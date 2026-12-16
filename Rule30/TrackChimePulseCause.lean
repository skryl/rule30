import Rule30.TrackChimePulseRace

/-! Diagnostic only. Inverting the actual command cell at emission
inverts both first possible breaks. The earlier observations at both
stations survive. The autonomous observer does not use this edit. -/
namespace Rule30.TrackChime.Pulse.Pair
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 180000

def invert (x : Row) (t : Nat) (j : Int) : Row :=
  fun k => if k=↑t+j then !run x t k else run x t k

def resume (y : Row) (t d u : Nat) :=
  run y (d+73400320+u) (station (t+d)) ^^ run y (d+u) (station (t+d))

def diagnostic (y : Row) (t q : Nat) := wins (resume y t 0) (resume y t (35*q)) q

variable {n t d : Nat} {x y : Row} {j : Int} {b : Bool}

theorem flipped (x : Row) (t : Nat) (j : Int) :
    Rightmost (invert x t j) (run x t) (↑t+j) := by
  constructor
  · simp [invert]
  intro k e
  rw [invert,if_neg (by omega)]

theorem reading (t d u : Nat) (x : Row) :
    probe x (t+d) u=resume (run x t) t d u := by
  rw [probe,broken,resume,←run_add,←run_add,
    show t+d+73400320+u-73400320=t+(d+u) by omega,
    show t+d+73400320+u=t+(d+73400320+u) by omega]

theorem changed (a : Prompt (probe x (t+d)) n b)
    (v : Rightmost y (run x t) (↑t+j)) (l : j+73400320+↑n= -1048576) :
    Prompt (resume y t d) n (!b) := by
  have early (k : Nat) (r : k<73400320+n) :
      run y (d+k) (station (t+d))=run (run x t) (d+k) (station (t+d)) :=
    (v.after (d+k)).2 _ (by unfold station;omega)
  constructor
  · intro k e
    have z := a.1 k e
    rw [reading,resume] at z
    rw [resume,Nat.add_assoc,early _ (by omega),early k (by omega),←Nat.add_assoc]
    exact z
  have z := a.2
  rw [reading,resume] at z
  have f := (v.after (d+73400320+n)).1
  rw [show ↑t+j+↑(d+73400320+n:Nat)=station (t+d) by unfold station;omega] at f
  rw [resume,early n (by omega),Bool.eq_not_of_ne f,←z]
  cases run (run x t) (d+n) (station (t+d)) <;> simp

variable {P w : Word} {H : Prop} (a : Board P w) (m : Nat)
    (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m) (e : a.R=73400320)
include h g l e

theorem causal (i : Nat) :
    diagnostic (invert a.x (tick a m i) (ray a m i)) (tick a m i) (span P w m i)=
      (!TrackTriplet.samples P w i) := by
  obtain ⟨u,v,depthOK⟩ := range a m l e i
  have f := watches a m h g l e i
  have z := flipped a.x (tick a m i) (ray a m i)
  have s := changed (x:=a.x) (t:=tick a m i) (j:=ray a m i) (n:=lag a m i-73400320) (d:=0) f.1 z (by omega)
  have r := changed (x:=a.x) (t:=tick a m i) (j:=ray a m i) (n:=lag a m i-73400320) (d:=35*span P w m i) f.2 z (by omega)
  exact won s r (by omega)

end Rule30.TrackChime.Pulse.Pair
