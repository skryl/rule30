import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverScript

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite patch with two blank exteriors, one independent time-zero cell per control bit, and a single raw result. The register starts at label two. The reader is low precisely for label zero.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

def seed (w : List Bool) := Machine.Fixed.supply 0 false (tape w)
def board (w : List Bool) := RingScan.row (seed w)
def sites (k : Nat) := (pins k).map (fun i => -((16+i:Nat):Int))
def place (k : Nat) : Int := ↑(cost k)-↑(15+span k:Nat)

theorem installed (w : List Bool) : (sites w.length).map (board w)=w := by
  have f : (fun i : Nat => board w (-((16+i:Nat):Int)))=tape w := by
    funext i
    rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show ((16+i:Nat):Int).toNat=16+i by omega]
    exact congrFun (Rec.tail _ _ 16) i
  rw [sites,List.map_map]
  exact (congrArg (List.map · (pins w.length)) f).trans (arrived w)

theorem onlySites (w v : List Bool) (l : w.length=v.length) (p : Int) (e : p ∉ sites w.length) :
    board w p=board v p := by
  rw [board,board,RingScan.row,RingScan.row]
  split
  · rfl
  rw [seed,seed,Machine.Fixed.supply,Machine.Fixed.supply,Rec.concat,Rec.concat]
  split
  · rfl
  exact separation w v l _ (fun r => e (List.mem_map.mpr ⟨_,r,by omega⟩))

theorem outside (w : List Bool) (p : Int) (l : p≤ -↑(16+span w.length:Nat) ∨ 0<p) :
    board w p=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [seed,Machine.Fixed.supply,Rec.concat,if_neg (by omega : ¬(-p).toNat<16),
    Machine.Fixed.preload]
  have e := congrFun (finite w) ((-p).toNat-16-span w.length)
  rw [drop,show span w.length+((-p).toNat-16-span w.length)=(-p).toNat-16 by omega] at e
  exact e

theorem test (hn : 2≤n) (h : LiveState x n j) : x (n-1)=decide (j≠0) := by
  let q (j : Digit) := if j=0 then warm else hot
  have e : ∀j : Digit,(incoming j)[0]?=some (q j) ∧ (q j).bit=decide (j≠0) := by
    decide +kernel
  have v : Mark x (n-1+1) (incoming j) := by rw [Nat.sub_add_cancel (by omega)];exact ⟨arrive h⟩
  exact (Field.extract v 0 (e j).1).trans (e j).2

theorem physical (w : List Bool) :
    Rule30.run (board w) (cost w.length) (place w.length)=decide (result w 2≠0) := by
  let x := Machine.Fixed.supply 0 false (stock w blank)
  obtain ⟨m,d⟩ := Machine.Fixed.start 0 false (stock w blank)
  have u : LiveState x 16 2 := ⟨m.pulses,m.mark⟩
  have e := test (by omega : 2≤16+span w.length) (execute w (by decide) u d).1
  have r : ∀i<16+span w.length,seed w i=x i := by
    intro i h
    unfold x
    rw [seed,Machine.Fixed.supply,Machine.Fixed.supply,Rec.concat,Rec.concat]
    split
    · rfl
    exact accurate w _ _ (by omega)
  have q := Machine.Fixed.tickSame r (cost w.length) (15+span w.length) (by omega)
  rw [show 16+span w.length-1=15+span w.length by omega] at e
  rw [←run_eq] at q
  simpa only [atTime,Cascade.frame,Int.zero_add,board,place] using q.trans e

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
