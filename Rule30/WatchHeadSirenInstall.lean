import Rule30.WatchHeadSirenIssued
import Rule30.WatchHeadSirenListen

/-! A single period-155 left background supplies the repeating
receiver for every program and input. Install an arbitrary finite
spacer followed by the literal retained Queue rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target encode)
open Watched (alarm pack pack_bit)
open Watched.Control (Code)

def payload (p : Program) (w : Word) (k : Nat) (u : Word) :=
  ((pack u ||| (Station.suffix p w ((panel p).tap k) <<< u.length)) <<< 1)

def top (p : Program) (k : Nat) (u : Word) := ↑u.length+2-(panel p).tap k

theorem retain (p : Program) (w : Word) (k : Nat) (u : Word) :
    ∀ i≥(panel p).tap k, waiting (payload p w k u) (top p k u+i)=install p 0 w i := by
  intro i h
  obtain ⟨r,rfl⟩ : ∃ r : Nat, i=(panel p).tap k+↑r :=
    ⟨(i-(panel p).tap k).toNat,by omega⟩
  rw [show top p k u+((panel p).tap k+↑r)=1+↑(u.length+r+1:Nat) by unfold top;omega,
    waiting,Watched.Control.launch,Watched.Control.right,payload,Nat.testBit_shiftLeft,
    decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,Nat.testBit_or,
    pack_bit,List.getElem?_eq_none (by omega),Nat.testBit_shiftLeft,decide_eq_true (by omega),
    Bool.true_and,show u.length+r-u.length=r by omega,Station.unpack,Queue.encoded]
  rfl

theorem literal (p : Program) (w : Word) (k : Nat) (u : Word) (i : Nat) (h : i<u.length) :
    waiting (payload p w k u) (2+↑i)=u[i] := by
  rw [show (2:Int)+↑i=1+↑(i+1:Nat) by omega,waiting,Watched.Control.launch,
    Watched.Control.right,payload,Nat.testBit_shiftLeft,decide_eq_true (by omega),
    Bool.true_and,Nat.add_sub_cancel,Nat.testBit_or,pack_bit,List.getElem?_eq_getElem h,
    Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and,Bool.or_false];rfl

def setup (p : Program) (w : Word) (k : Nat) (u : Word) : Mount p w where
  x := waiting (payload p w k u)
  d := top p k u
  b := -top p k u
  k := k
  tail := by
    intro i
    rw [reference,show top p k u+(-top p k u-↑i)= -↑i by omega,
      waiting,Watched.Control.launch,Watched.Control.left]
    rfl
  cover := retain p w k u

theorem awakeAt (p : Program) (w : Word) (k : Nat) (u : Word) :
    awake (setup p w k u).x :=
  ⟨true,payload p w k u,rfl,by simp [payload,Nat.testBit_shiftLeft]⟩

def stationCode (p : Target) (k : Code Nat) (u : Code Word) :=
  Watched.Control.encoding (fun _ => [])
    (fun w => payload (target p).prog (encode w) (k w) (u w))

def recorder (p : Target) (k : Code Nat) (u : Code Word) (w : Word) : Board p w :=
  setup (target p).prog (encode w) (k w) (u w)

theorem installed (p : Target) (k : Code Nat) (u : Code Word) (w : Word) :
    (stationCode p k u).row w=(recorder p k u w).x := by
  rw [stationCode,Watched.Control.encoded _ _ _ (by rfl)]
  rfl

theorem recording (p : Target) (k : Code Nat) (u : Code Word) (w : Word) :
    alarm.eventually ((stationCode p k u).row w) ↔
      ∃ t, enable (run (recorder p k u w).x t) ∧ run (recorder p k u w).x t 2=false := by
  rw [installed]
  exact response (awakeAt ..)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
