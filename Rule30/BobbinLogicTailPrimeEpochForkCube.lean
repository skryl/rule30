import Rule30.BobbinLogicTailPrimeEpochForkCalibrate
import Rule30.BobbinLogicTailPrimeEpochForkVisit

/-!
All 256 ternary Boolean gates on three independent positive pins
appear together. The second digit mixes two of the pins, so one
fixed permutation of the eight truth-table rows gives the output
ports for the original inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Cube
open Bank

def row (c a b : Bool) : Row := fun j =>
  if j<0 then stock j else (layout c a b).testBit j.toNat

def map (g : Fin 256) : Fin 256 :=
  ⟨((g.val &&& 10) ||| ((g.val &&& 49) <<< 2) ||| ((g.val &&& 196) >>> 2))%256,by omega⟩

def site (g : Fin 256) := probe (map g)

private theorem table : ∀(c a b : Bool) (i : Fin 122), (layout c a b).testBit i.val =
    if i.val=65 then c else if i.val=72 then a else if i.val=73 then b else
    (layout false false false).testBit i.val := by
  decide +kernel

theorem pins (c a b : Bool) (j : Int) :
    row c a b j=if j<0 then stock j else if j=65 then c else if j=72 then a else
      if j=73 then b else if j<122 then (layout false false false).testBit j.toNat
      else false := by
  rw [row]
  by_cases l : j<0
  · rw [if_pos l,if_pos l]
  rw [if_neg l,if_neg l]
  by_cases u : j<122
  · rw [if_pos u]
    have q := table c a b ⟨j.toNat,by omega⟩
    simpa only [show j.toNat=65 ↔ j=65 by omega,show j.toNat=72 ↔ j=72 by omega,
      show j.toNat=73 ↔ j=73 by omega] using q
  have q : layout c a b<2^122 := by cases c <;> cases a <;> cases b <;> decide
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg u]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem initial (c a b : Bool) : Holds (row c a b) Bank.width (layout c a b) :=
  ⟨fun _ l => if_pos (by omega),fun _ _ => if_neg (by omega)⟩

private theorem permuted : ∀(g : Fin 256) (c a b : Bool),
    (map g).val.testBit (index c (data c a b) b)=g.val.testBit (index c a b) := by
  decide +kernel

theorem library {x : Row} {c a b : Bool} (h : Holds x Bank.width (layout c a b)) (q : Nat) :
    let y := ray x (10752+24*q)
    Visit y c (data c a b) b ∧ ∀g : Fin 256,y (site g)=g.val.testBit (index c a b) := by
  rw [Carrier.add]
  have v := Bank.visit (Bank.lap (reaches h) q)
  exact ⟨v,fun g => (v.display (map g)).trans (permuted _ _ _ _)⟩

theorem physical (c a b : Bool) (q : Nat) (g : Fin 256) :
    let t := 10752+24*q
    Rule30.run (row c a b) t (↑(site g)-↑t)=g.val.testBit (index c a b) :=
  (library (initial c a b) q).2 g

end Cube
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
