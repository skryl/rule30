import Rule30.TrackChimeShortResult

/-! One-cell intervention diagnostic for the six-bit reader. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open Pulse.Pair (invert flipped Prompt)
set_option Elab.async false
set_option maxHeartbeats 1400000

def resume (y : Row) (t d n : Nat) := run y (d+n) (station (t+d))

def resumed (y : Row) (t d s : Nat) :=
  alarm (resume y t d s) (resume y t d (s+1)) (resume y t d (s+2)) (resume y t d (s+3))
    (resume y t d (s+4)) (resume y t d (s+5))

def diagnostic (y : Row) (t q : Nat) :=
  Pulse.Pair.wins (resumed y t 0) (resumed y t (35*q)) q

variable {P w : Word} {H : Prop} {t d u : Nat} {j : Int} {b : Bool} {y : Row}

theorem changed (h : Pulse.Signal (row P w) (t+d) j b)
    (e : Rightmost y (run (row P w) t) (↑t+j)) (a : j+↑u= -1) (l : 5≤u) :
    Prompt (resumed y t d) (u-5) (!b) := by
  have v (n : Nat) (p : n<u) : resume y t d n=rhythm n := by
    rw [resume,(e.after (d+n)).2 _ (by unfold station;omega),←run_add,←Nat.add_assoc]
    exact clean h a p
  have z : resume y t d u=(rhythm u ^^ (!b)) := by
    have f := (e.after (d+u)).1
    rw [show ↑t+j+↑(d+u:Nat)=station (t+d) by unfold station;omega] at f
    rw [resume,Bool.eq_not_of_ne f,←run_add,←Nat.add_assoc,←show
      view (row P w) (t+d) u=run (row P w) (t+d+u) (station (t+d)) from rfl,trip h a]
    cases rhythm u <;> simp
  constructor
  · intro k p
    rw [resumed,v _ (by omega),v _ (by omega),v _ (by omega),
      v _ (by omega),v _ (by omega),v _ (by omega)]
    simpa only [Bool.xor_false] using legal k false
  rw [resumed,v _ (by omega),v _ (by omega),v _ (by omega),
    v _ (by omega),v _ (by omega),Nat.sub_add_cancel l,z]
  have q := legal (u-5) (!b)
  rw [Nat.sub_add_cancel l] at q
  exact q

theorem causal (h : Latch.Emitter P w H) (i : Nat) :
    diagnostic (invert (row P w) (start P w i) (ray P w i))
      (start P w i) (Pulse.Pair.span P w 1 i)=(!TrackTriplet.samples P w i) := by
  obtain ⟨u,v,edge⟩ := boundsAt P w i
  have z := flipped (row P w) (start P w i) (ray P w i)
  have f : Pulse.Signal (row P w) (start P w i+0) (ray P w i) (TrackTriplet.samples P w i) := by
    rw [Nat.add_zero]
    exact capture h i
  have g := complement h i
  rw [next,Pulse.Pair.other] at g
  have s := changed f z edge (by omega)
  have r := changed g z edge (by omega)
  have := Pulse.Pair.long P w 1 i
  exact Pulse.Pair.won s r (by omega)

end Rule30.TrackChime.Short
