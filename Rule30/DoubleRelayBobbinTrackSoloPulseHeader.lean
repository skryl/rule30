import Rule30.DoubleRelayBobbinTrackSoloMoorPair

/-! Literal twelve-bit header for the two-rule system 0, 10. Kernel-checked rolling masks locate tap 7 and both reachable physical contact values. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace PulseLatch
open Drift (pack)
open Locator.Probe (east beginAt begin_iff)
open Retry.Sparse (emission)

open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

def p : CTS.Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [false] else [true,false]

def input (b : Bool) : Word := [b,true]

theorem payload : Queue.data p=[false,true,false,false,false,true,true,false,false,true] := by
  have e : Queue.width p=5 := by
    change max (Nat.log2 2) (max (Nat.log2 19) 0)+1=5
    simp [Nat.log2];decide
  apply List.ext_getElem
  · rw [Queue.length,e];rfl
  intro i hi hv
  change i<10 at hv
  let k : Fin p.size := ⟨i/5,by change i/5<2;omega⟩
  have t := Queue.cell p k (i%5) (by rw [e];omega)
  rw [e,show 5*k.val+i%5=i by dsimp [k];omega,List.getElem?_eq_getElem hi] at t
  change (Queue.data p)[i]=(Queue.signals (p.rules k)).testBit (i%5) at t
  rw [t]
  have r : ∀i : Fin 10, (Queue.signals (if i.val/5=0 then [false] else [true,false])).testBit
      (i.val%5)=[false,true,false,false,false,true,true,false,false,true][i.val] := by
    decide +kernel
  exact r ⟨i,hv⟩

theorem P : (Queue.panel p).P=16384 := by rw [Moor.period,Moor.width,payload];rfl

theorem g : east p=11 := by rw [Locator.Probe.east,payload];rfl

theorem core : Top (Origin.core p) (-33) 0x198a00000000 := by
  have e : Origin.core p=HeadSplit.header 10 0x262 := by
    change HeadSplit.header (Queue.data p).length _=_
    rw [payload]
    rfl
  rw [e]
  intro i
  by_cases l : i<45
  · exact (show ∀j : Fin 45,HeadSplit.header 10 0x262 (-33+↑j.val)=(0x198a00000000:Nat).testBit j.val
      by decide +kernel) ⟨i,l⟩
  rw [HeadSplit.above _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 0x198a00000000<2^45)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

private theorem carries : Ray.walk 0x176d80000000 (16384*2^7)=0x176d80000000 ^^^ 1 :=
  Queue.Fast.Film.verify (w:=45) (n:=22) (by decide +kernel)

theorem tap : (Queue.panel p).tap 7= -33 := by
  let q := Queue.panel p
  have h : Rightmost (q.stream (0+2^7*1)) (q.stream 0) (q.tap 7) := by
    refine ⟨?_,fun i l => q.periodic _ _ _ _ l⟩
    rw [q.stride,decide_eq_true (by decide : 1%2=1),Bool.xor_true]
    simp
  have y : Top (q.stream 0) (-33) 0x176d80000000 := by
    rw [q.fromSeed,Nat.mul_zero,Nat.zero_add]
    exact core.run 1
  have r : Rightmost (q.stream (0+2^7*1)) (q.stream 0) (-33) := by
    rw [←q.clock]
    apply y.changed
    unfold q
    rw [P]
    exact carries
  rcases Int.lt_trichotomy (q.tap 7) (-33) with l|l|l
  · exact False.elim (r.1 (h.2 _ l))
  · exact l
  exact False.elim (h.1 (r.2 _ l))

theorem aperture : Drift.data p 2=44 := by
  rw [Drift.data,date,Retry.Sparse.tick,g,Queue.Diagonal.date,show 3*2+1=7 by rfl,tap]
  rfl

def residue (b : Bool) := if b then 11 else 13

theorem cells (b : Bool) :
    Ruler.frame ((Queue.panel p).stream (residue b)) 44 (-33)=(!b) := by
  have r : ∀z t,Ray.walk 0x198a00000000 t=z →
      Ruler.frame (Origin.core p) t (-33)=(z:Nat).testBit 0 := by
    intro z t h
    have a := core.run t 0
    rwa [h,Int.natCast_zero,Int.add_zero] at a
  rw [(Queue.panel p).fromSeed,←Ruler.add,P]
  cases b
  · exact r 0x17ecc06f5cb9 213037
      (Queue.Fast.Film.verify (w:=45) (n:=22) (by decide +kernel))
  exact r 0x17ecc06f73dc 180269
    (Queue.Fast.Film.verify (w:=45) (n:=22) (by decide +kernel))

end PulseLatch

end Rule30.DoubleRelay.Bobbin.Track.Solo
