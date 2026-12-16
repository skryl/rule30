import Rule30.CopperUnisonResult
import Rule30.DoubleRelayBobbinTrackLatchAlignment

/-! Use every intervening filler position freely. The halving sweeps and the subsequent 010 table are ordinary eight-rule source steps. -/
namespace Rule30.Copper.Octave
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
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def R (h : Nat) := 2^h
abbrev Fill (h : Nat) := Fin 5 → Fin (R h-1) → Bool
def tile {h : Nat} (z : Fill h) (i : Fin 5) (a : Bool) := a::List.ofFn (z i)
def word {h : Nat} (z : Fill h) (b : Bool) :=
  tile z 0 false ++ (tile z 1 false ++ (tile z 2 b ++ (tile z 3 false ++ tile z 4 false)))
def tape {h : Nat} (z : Fill h) (b : Bool) := Weave.input (word z b)
def p := program payload
def root {h : Nat} (z : Fill h) (b : Bool) := CTS.initial p (tape z b)
def now {h : Nat} (z : Fill h) (b : Bool) := state p (tape z b)
def preludeCount (h : Nat) := 200*(R h-1)
def K (h : Nat) := preludeCount h+109
def rank (h : Nat) := 16*R h+1

variable {h : Nat} (z : Fill h)

theorem positive (h : Nat) : 0<R h := Nat.two_pow_pos _

theorem term (i : Fin 5) (a : Bool) : (tile z i a).length=R h := by
  rw [tile,List.length_cons,List.length_ofFn]
  have := positive h
  omega

theorem length (b : Bool) : (word z b).length=2^h*5 := by
  simp only [word,List.length_append,term,R]
  omega

theorem full (b : Bool) : (tape z b).length=40*R h := by
  rw [tape,Weave.length,length,R]
  omega

theorem selected (b : Bool) :
    Track.pick (2^h) 0 (word z b)=Track.Latch.Pair.word b := by
  have q : 0<2^h := positive h
  rw [word,front_pick _ _ q (term z 0 false) rfl,front_pick _ _ q (term z 1 false) rfl,
    front_pick _ _ q (term z 2 b) rfl,front_pick _ _ q (term z 3 false) rfl,
    Track.Latch.Silence.tile_pick _ q (term z 4 false) rfl]
  rfl

theorem prepared (b : Bool) :
    (Track.Latch.machine payload).state (false,word z b) h=(false,Track.Latch.Pair.word b) ∧
    iterateSource CTS.next (root z b) (preludeCount h)=
      Track.Latch.initial payload (Track.Latch.Pair.word b) := by
  have t := selected_at payload (word z b) h 5 (length z b)
  rw [selected,show 40*(2^h-1)*5=preludeCount h by unfold preludeCount R;omega] at t
  exact t

theorem ready (b : Bool) (i : Nat) : live p (tape z b) i := by
  have a : word z b≠[] := List.length_pos_iff.mp (by
    rw [length]
    have := Nat.two_pow_pos h
    omega)
  exact fun j _ => Track.Latch.forever payload (false,word z b) a j

theorem wide (i : Nat) :
    2≤((Track.Latch.machine payload).state (false,word z true) i).2.length := by
  by_cases y : h≤i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le y
    rw [Weave.Machine.advance,(prepared z true).1]
    exact Track.Latch.Pair.wide j
  apply Nat.le_of_not_gt
  intro m
  have t := Track.Latch.wide payload (false,word z true) i
  have a := Nat.le_trans t (Nat.mul_le_mul_left (2^i) (show
      ((Track.Latch.machine payload).state (false,word z true) i).2.length≤1 by omega))
  rw [Nat.mul_one] at a
  change (word z true).length≤_ at a
  rw [length] at a
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show i≤h by omega)
  have c := Nat.two_pow_pos h
  omega

end Rule30.Copper.Octave
