import Rule30.TrackSpoolQuotientDelayTrail

/-!
An arbitrary finite western receiver followed by one fixed 1 and
blank space. Every power of two in the delay changes a first cell.
Before that cell, all higher powers are invisible.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

structure Panel where
  width : Nat
  word : Nat

namespace Panel
variable (p : Panel)

def patch : Row := fun i =>
  if i< -↑p.width then decide (i= -1-↑p.width)
  else p.word.testBit (i+↑p.width).toNat

def initial := Time.west p.patch 0

theorem strip : Strip p.patch (0-↑p.width) p.width p.word := by
  intro i _
  rw [patch,if_neg (by omega),show ((0:Int)-↑p.width+↑i+↑p.width).toNat=i by omega]

theorem front (n : Nat) : Accumulator.Front (Spread.flow n p.initial) (p.width+2*n) := by
  induction n with
  | zero =>
    change Accumulator.Front p.initial p.width
    constructor
    · rw [initial,Time.west,patch,if_pos (by omega),decide_eq_true (by omega)]
    intro i h
    rw [initial,Time.west,patch,if_pos (by omega),decide_eq_false (by omega)]
  | succ n ih =>
    rw [Spread.flow,show p.width+2*(n+1)=p.width+2*n+2 by omega]
    exact ih.next _

def lap : Transform := fun x =>
  Time.toggle p.initial (Spread.flow 68 (Time.toggle p.initial x))

theorem laps (m : Nat) :
    Arithmetic.iterate p.lap m Odometer.blank=Time.toggle p.initial (Spread.flow (68*m) p.initial) := by
  induction m with
  | zero =>
    funext i
    change false=(p.initial i ^^ p.initial i)
    simp
  | succ m ih =>
    rw [Arithmetic.iterate]
    change p.lap (Arithmetic.iterate p.lap m Odometer.blank)=_
    rw [ih,lap,Time.twice,Nat.mul_succ,Spread.roll]

def dial : Odometer.Clock where
  step := p.lap
  lawful := ((Time.lawful _).comp (Spread.law 68)).comp (Time.lawful _)
  bound := fun i => p.width+2*(68*2^i)
  live := by
    intro i
    have a : 0<2^i := Nat.two_pow_pos _
    have s : Accumulator.Front p.initial p.width := p.front 0
    rw [laps,Time.toggle,(p.front (68*2^i)).1,s.2 _ (by omega)]
    rfl

def lens : Transform := fun y => Spread.flow 146 (Time.toggle p.initial y)
theorem lawful : Unitriangular p.lens := (Time.lawful _).comp (Spread.law _)
def raw (m : Nat) := p.lens (p.dial.state m)

theorem concrete (m : Nat) : p.raw m=Spread.flow (146+68*m) p.initial := by
  change Spread.flow _ (Time.toggle _ (Arithmetic.iterate p.lap m Odometer.blank))=_
  rw [laps,Time.twice,Nat.add_comm 146,Spread.roll]

theorem bounds (i : Nat) : i≤p.dial.tap i ∧ p.dial.tap i≤p.width+136*2^i := by
  refine ⟨?_,by have u : p.dial.tap i≤p.width+2*(68*2^i) := p.dial.bounded i;omega⟩
  induction i with
  | zero => omega
  | succ i ih => have := p.dial.grows i;omega

theorem lower (m i n k : Nat) (h : k<p.dial.tap i) :
    p.raw (m+2^i*n) k=p.raw m k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (p.dial.same p.lawful _ i k h).trans ih

theorem higher (m i n k : Nat) (h : k≤p.dial.tap i) :
    p.raw (m+2^(i+1)*n) k=p.raw m k :=
  p.lower m _ _ _ (Nat.lt_of_le_of_lt h (p.dial.grows i))

def edge (m : Nat) := p.width+292+136*m

theorem last (m : Nat) : Accumulator.Front (p.raw m) (p.edge m) := by
  rw [concrete,edge,show p.width+292+136*m=p.width+2*(146+68*m) by omega]
  exact p.front _

end Panel
end Rule30.TrackSpool.Quotient.Delay.Trail
