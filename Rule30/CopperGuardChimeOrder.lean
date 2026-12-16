import Rule30.CopperGuardChimePath
import Rule30.DoubleRelayBobbinUniversalBinaryExact
import Rule30.DoubleRelayBobbinTrackFixed
/-!
Monotonicity of the actual finite Track input age in the first
counter. The explicit length formula avoids expanding the compiler.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin

theorem longer {w v : Word} (h : w.length<v.length) : age 0 w<age 0 v := by
  have a := (Queue.Binary.bounds w).2
  have b := (Queue.Binary.bounds v).1
  have c := Nat.pow_le_pow_right (by decide : 0<2) (show w.length+1≤v.length from h)
  rw [age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  omega

theorem level {x y : Nat} (h : 0<x) (e : 2*x≤y) : x.log2<y.log2 := by
  have c := Nat.log2_self_le (Nat.ne_of_gt h)
  apply (Nat.le_log2 (show y≠0 by omega)).mpr
  rw [Nat.pow_succ]
  omega

theorem size {x y : Nat} (h : 0<x) (e : 2*x≤y) :
    (Track.Fixed.tape x).length<(Track.Fixed.tape y).length := by
  change (Track.Binary.input Universal.program ⟨Universal.entry,x,0⟩).length<
    (Track.Binary.input Universal.program ⟨Universal.entry,y,0⟩).length
  rw [Universal.binary_input,Universal.binary_input]
  have f := Nat.pow_le_pow_right (by decide : 0<2)
    (show x.log2+1≤y.log2 from level h e)
  have g := Nat.two_pow_pos y.log2
  rw [Nat.pow_succ _ y.log2]
  omega

theorem power (p x y i : Nat) : 0<Universal.pack p x y i 0 0 := by
  rw [Universal.pack]
  repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | decide

theorem growth (p x y i n : Nat) :
    2*Universal.pack p x y i 0 0≤Universal.pack p (x+1+n) y i 0 0 := by
  induction n with
  | zero => rw [Nat.add_zero,Universal.X];omega
  | succ n ih => rw [←Nat.add_assoc,Universal.X];omega

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (i : Fin m) (y : Nat)

def order (x : Nat) := age 0 (Track.Fixed.input p ⟨i,x,y⟩)

theorem strict {x z : Nat} (l : x<z) : order p i y x<order p i y z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show x+1≤z from l)
  exact longer (size (power (Universal.data p) x y (3*i.val)) (growth _ _ _ _ n))

theorem ordered (x z : Nat) : order p i y x<order p i y z ↔ x<z := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x z with a|a|a
    · exact a
    · subst z;exact (Nat.lt_irrefl _ h).elim
    exact (Nat.not_lt.mpr (Nat.le_of_lt (strict p i y a)) h).elim
  exact strict p i y

end Rule30.Copper.GuardChime
