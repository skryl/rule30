import Rule30.DoubleRelayBobbinTrackSoloMoor
import Rule30.CompassQueueFastFilm

/-! A common initial pulse and nine common western cells on two variations. Both generated decisions occur during the silent interval. The physical carrier and its taps are checked from the two-rule header. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

namespace Trial
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

/-- The two states append 0 and 1 respectively. -/
def p : CTS.Program where
  size := 2
  positive := by decide
  rules i := [decide (i.val=1)]

def input (b : Bool) : Word := [b,true]
def shared : Word := [true,false,false,false,true]
def x (b : Bool) := board p shared (input b)

theorem payload : Queue.data p=[false,true,true,true] := by
  have e : Queue.width p=2 := by
    change max (Nat.log2 2) (max (Nat.log2 3) 0)+1=2
    simp [Nat.log2]
  apply List.ext_getElem
  · rw [Queue.length,e];rfl
  intro i hi hv
  change i<4 at hv
  let k : Fin p.size := ⟨i/2,by change i/2<2;omega⟩
  have t := Queue.cell p k (i%2) (by rw [e];omega)
  rw [e,show 2*k.val+i%2=i by dsimp [k];omega,List.getElem?_eq_getElem hi] at t
  change (Queue.data p)[i]=(Queue.signals (p.rules k)).testBit (i%2) at t
  rw [t]
  unfold k
  match i with
  | 0 => change (Queue.signals [false]).testBit 0=false;decide +kernel
  | 1 => change (Queue.signals [false]).testBit 1=true;decide +kernel
  | 2 => change (Queue.signals [true]).testBit 0=true;decide +kernel
  | 3 => change (Queue.signals [true]).testBit 1=true;decide +kernel
  | _+4 => omega

theorem P : (Queue.panel p).P=256 := by rw [period,width,payload];rfl
theorem g : east p=5 := by rw [Locator.Probe.east,payload];rfl
theorem fit (b : Bool) : Fits shared (input b) := by
  unfold Fits
  cases b <;> decide +kernel

def silence (b : Bool) := if b then 1021184 else 1022208
def emits (b : Bool) := if b then 870656 else 117504

theorem timings (b : Bool) :
    release p shared (input b)=silence b ∧ emission p (input b) 2 .head=emits b := by
  have y := Retry.timing p (input b) 2
  have u : Retry.tape p (input b) 2=if b then [false,true] else [true] := by
    cases b <;> rfl
  change _ ∧ Retry.elapsed p (input b) 2+(Queue.panel p).P*Queue.launch _ _=
    (Queue.panel p).P*Queue.launch _ (Retry.tape p (input b) 2) at y
  rw [P,u] at y
  rw [release,wait,P,emission,P]
  cases b <;> simp [silence,emits,input,delay,shared,pack,Queue.formula,Queue.body,
    Bool.toNat,Retry.due] at y ⊢ <;> omega

theorem same :
    Center.Edge (x true) (-1049351) ∧ Center.Edge (x false) (-1049351) ∧
    ∀t,Carrier.Agree (-1049343) (Carrier.ray (x true) t) (Carrier.ray (x false) t) := by
  have h : west p shared= -1049351 := by rw [west,P,g];decide +kernel
  have k : width p=8 := by rw [width,payload];rfl
  exact ⟨h ▸ edge p (fit true),h ▸ edge p (fit false),fun t =>
    by simpa only [h,k] using common p (fit true) (fit false) t⟩

theorem core : Top (Origin.core p) (-28) 0x3d0000000 := by
  have e : Origin.core p=HeadSplit.header 4 14 := by
    change HeadSplit.header (Queue.data p).length _=_
    rw [payload]
    rfl
  rw [e]
  intro i
  by_cases l : i<34
  · exact (show ∀j : Fin 34,HeadSplit.header 4 14 (-28+↑j.val)=(0x3d0000000:Nat).testBit j.val
      by decide +kernel) ⟨i,l⟩
  rw [HeadSplit.above _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 0x3d0000000<2^34)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

set_option maxHeartbeats 3500000 in
theorem tap : (Queue.panel p).tap 7= -28 := by
  let q := Queue.panel p
  have h : Rightmost (q.stream (0+2^7*1)) (q.stream 0) (q.tap 7) := by
    refine ⟨?_,fun i l => q.periodic _ _ _ _ l⟩
    rw [q.stride,decide_eq_true (by decide : 1%2=1),Bool.xor_true]
    simp
  have y : Top (q.stream 0) (-28) 0x22c000000 := by
    rw [q.fromSeed,Nat.mul_zero,Nat.zero_add]
    exact core.run 1
  have r : Rightmost (q.stream (0+2^7*1)) (q.stream 0) (-28) := by
    rw [←q.clock]
    apply y.changed
    unfold q
    rw [P]
    exact Queue.Fast.Film.verify (w:=34) (n:=16) (by decide +kernel)
  rcases Int.lt_trichotomy (q.tap 7) (-28) with l|l|l
  · exact False.elim (r.1 (h.2 _ l))
  · exact l
  exact False.elim (h.1 (r.2 _ l))
end Trial

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo
