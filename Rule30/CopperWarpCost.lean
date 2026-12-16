import Rule30.CopperWarpAssembly

/-! Coarse upper bound on raw cyclic-tag commands plus remaining tape after one local growth. The bound uses static lengths only. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
open DoubleRelay.Bobbin
open Weave.Counter (Program Cell controller width chosen pack order stopping jump Fits)
set_option maxRecDepth 4096
variable {Q : Type}

open Track (Select pick)
open Track.Timing (ones commands)

private theorem half (j n : Nat) : Track.Timing.base j n≤40*n+20*j := by
  induction j generalizing n with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [Track.Timing.base]
    have := ih ((n+1)/2)
    omega

private theorem emit (P w : Word) (p : 0<P.length) :
    (w.flatMap (Track.emit P)).length≤P.length*w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Track.emit]
    cases b <;> simp only [if_true,Bool.false_eq_true,if_false,List.length_singleton] <;> omega

private theorem room (w : Word) (m j c n : Nat) (p : 0<m) (a : m≤n) (b : w.length≤2*n) :
    m*c*(pick m j w).length≤3*n*c := by
  have d : m*(pick m j w).length≤3*n := by
    rw [Track.pick_length]
    have := Nat.mul_div_le (w.length+m-1-j) m
    omega
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ d

theorem budget (P w : Word) (h c n : Nat) (a : 2^(h+2)≤n)
    (b : w.length≤2*n) (p : P.length=2^(h+2)*c*2) (d : 66≤c) :
    commands P w h+8*(Select P w h).length+4≤256*n*c := by
  have f : P.length=2^(h+1)*c*4 := by
    rw [p,Nat.pow_succ 2 (h+1),Nat.mul_right_comm (2^(h+1)) 2];omega
  have y := Nat.lt_two_pow_self (n:=h+2)
  have hn : 0<n := by omega
  have g := room w (2^(h+2)) (2^(h+1)) c n (Nat.two_pow_pos _) a b
  have u : 2^(h+1)≤n := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a
  have z := room w (2^(h+1)) 0 c n (Nat.two_pow_pos _) u b
  have v : 0<P.length := by rw [p];exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by decide)
  have e := emit P (pick (2^(h+2)) (2^(h+1)) w) v
  rw [p,Nat.mul_right_comm _ 2] at e
  have r : ones (pick (2^(h+1)) 0 w)≤(pick (2^(h+1)) 0 w).length := List.length_filter_le _ _
  have q := Nat.mul_le_mul (Nat.sub_le P.length 1) r
  conv at q => rhs;rw [f,Nat.mul_right_comm _ 4]
  have m := Nat.mul_le_mul_left n d
  have j := half (h+2) w.length
  rw [Track.Timing.commands,Track.Select,Nat.mul_assoc 8,Nat.mul_assoc 256]
  rw [Nat.mul_assoc 3] at g z
  rw [Nat.mul_comm n 66] at m
  omega

end Rule30.Copper.Warp
