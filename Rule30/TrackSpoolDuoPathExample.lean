import Rule30.TrackSpoolDuoPathTrial
import Rule30.TrackSpoolDuoTwinPairReverse

/-! Equal-size hard case. The same fixed spacetime cell is lit
for every input. Removing it preserves the first decision, flips
the second one and reverses the alarm for every positive X. The
eastern display on the same row is causally insulated. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Example
open DoubleRelay.Bobbin Track
open LampStop Bank
open HiddenTile.Register (detector)
open Pair.Example (program bank live)
set_option Elab.async false
set_option maxHeartbeats 180000

def row (x y m : Nat) := Joint.row program 0 (bank x y m) (bank x y m)
def z (m : Nat) := Joint.anchor program 0 m m
def mcount (m : Nat) := 3*m+1

theorem nextLive (x y : Nat) : ¬Two.stopped program (Two.step program (Pair.Example.start x y)) := by
  cases x
  · change Two.Instr.incX (2:Fin 4)≠.halt
    decide
  change Two.Instr.decX (2:Fin 4) 3≠.halt
  decide

variable {x y m : Nat} (e : 2^x+2^y≤m)
include e

theorem count : Dual.count (bank x y m) (bank x y m)=mcount m := by
  rw [Dual.count,Pair.Example.length e,mcount];omega

theorem displayed :
    let w := row x y m
    let b := bank x y m
    Result program (Pair.Example.start x y) 0 b b w (z m) ∧
    (∀t,detector.fires (run w t) ↔ t=Bank.date (mcount m) ∧
      Halts (Two.step program) (Two.stopped program) (Pair.Example.start x y)) := by
  have a := Pair.Example.fit x y m
  obtain ⟨k,_,_,_,d⟩ := Joint.two program (Pair.Example.start x y) a a (live x y) (nextLive x y)
  rw [Pair.Example.length e] at k
  rw [count e] at d
  refine ⟨k,fun t => ?_⟩
  rw [Pair.Example.halts,←Pair.Example.stops]
  exact d t

theorem firstLit : Dual.raw (row x y m) (mcount m) 0=true := by
  have l : 0<(bank x y m).length := by rw [Pair.Example.length e];have := Nat.two_pow_pos x;have := Nat.two_pow_pos y;omega
  have k := Dual.displayed program 0
    (Joint.west program 0 (bank x y m) (bank x y m)) 0 l
  rw [count e] at k
  have a : 2^x=(2^x-1)+1 := by have := Nat.two_pow_pos x;omega
  have b : ∃u,bank x y m=some true::u := by
    unfold Pair.Example.bank Twin.initial
    change ∃u,List.replicate (2^x) (some true) ++ _ ++ _=some true::u
    rw [a,List.replicate_succ,List.cons_append,List.cons_append]
    exact ⟨_,rfl⟩
  obtain ⟨u,f⟩ := b
  have j : ((Twin.halve (Twin.axis (program 0)) false (bank x y m)).map
      (Twin.hit (Twin.axis (program 0))))[0]?=some true := by rw [f];rfl
  exact Option.some.inj (k.symm.trans j)

theorem change (l : 0<x) :
    let w := row x y m
    let n := mcount m
    let f := Dual.altered w n 0
    let d := Dual.tick 0
    let a := Dual.site n (n-1)
    Dual.raw w n 0=true ∧
    (∀i,f d i≠run w d i ↔ i=a) ∧
    Pair.read w n=⟨false,decide (x=1)⟩ ∧
    Bank.observed f n n 0=⟨false,!decide (x=1)⟩ ∧
    (∀t,detector.fires (run w t) ↔ t=Bank.date n ∧ x=1) ∧
    (∀t,detector.fires (f t) ↔ t=Bank.date n ∧ x≠1) ∧
    (∀i,let j := Path.date program 0 (m+m+2) i
        screen program 0 (z m) (m+m+2) m i j (f j) (f (j+1))=
          observe program 0 w (z m) (m+m+2) m i) := by
  have a := Pair.Example.fit x y m
  have k : 0<(bank x y m).length := by rw [Pair.Example.length e];have := Nat.two_pow_pos x;have := Nat.two_pow_pos y;omega
  have r := Dual.cause program (Pair.Example.start x y)
    (Joint.west program 0 (bank x y m) (bank x y m)) a a (live x y) 0 k
    (by rw [count e];exact firstLit e)
  rw [count e] at r
  obtain ⟨b,c,d,s,t⟩ := r
  rw [Pair.Example.original y l] at c d
  refine ⟨firstLit e,b,c,d,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [←Pair.Example.stops]
    exact s i
  · exact (t i).trans (and_congr_right fun _ => Pair.Example.opposite y l)
  have j := (Joint.unchanged program 0 (bank x y m) (bank x y m) 0 i).2
  rw [count e,size,Pair.Example.length e] at j
  exact j

end Rule30.TrackSpool.Duo.Twins.Path.Example
