import Rule30.GridRevisitPhaseForkWakeSubtractPort
import Rule30.LampStopBorrowSingle

/-!
The first visible command bit becomes the initial borrow of an
arbitrary-width serial decrement. The command and the operand are
disjoint. The entire western tape is the same for every command
polarity and every delay in the specified progression.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
open HiddenTile (Strip)
open Ruler (frame)
open Arithmetic (Tape Agree)
open TrackSpool.Quotient.Delay
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open LampStop
set_option maxHeartbeats 2500000

def digits (v : List Digit) : Tape :=
  Time.west (Borrow.setup 0 (fun _=>false) (false,false) v) 0

theorem install {x : Row} {j : Int} {n : Nat} {v : List Digit}
    (z : Agree n (Time.west x j) (digits v)) (m : 2*v.length≤n) :
    x=Borrow.setup j x (x j,x (j+1)) v := by
  funext i
  by_cases h : j-2*↑v.length≤i ∧ i<j
  · have g := z (j-1-i).toNat (by omega)
    rw [Time.west,digits,Time.west,show j-1-↑(j-1-i).toNat=i by omega,
        show (0:Int)-1-↑(j-1-i).toNat=i-j by omega,Borrow.setup,if_pos (by omega)] at g
    rw [Borrow.setup,if_pos h,g]
    congr 1
    omega
  rw [Borrow.setup,if_neg h]
  split
  · subst i;rfl
  split
  · subst i;rfl
  rfl

theorem operand {x : Row} {j : Int} {n : Nat} {v : List Digit}
    (z : Agree n (Time.west x j) (digits v)) (m : 2*v.length≤n) :
    Borrow.Reads x (j-1) 0 v := by
  have e := Borrow.operands j x (x j,x (j+1)) v
  rwa [←install z m] at e

theorem later (x : Row) (t r : Nat) (i : Int) :
    run (frame x t) r i=run x (t+r) (i+↑t) := by
  have h := congrFun (Ruler.add x t r) (i-↑r)
  simp only [frame,Int.natCast_add,show i-↑r+(↑t+↑r)=i+↑t by omega,
    show i-↑r+↑r=i by omega] at h
  exact h.symm

namespace First

def pad : Pad := ⟨0,0,14⟩
def index (a m : Nat) (w : List Bool) := pad.index a (6*w.length) m
def source (a m : Nat) (w : List Bool) (c : Bool) :=
  pad.command a (6*w.length) (digits (Borrow.Single.program w)) (index a m w) c
def date (a m : Nat) (w : List Bool) := pad.date (index a m w)
def contact (a m : Nat) (w : List Bool) (c : Bool) := frame (source a m w c) (date a m w)
def ray := pad.ray

theorem valid : pad.Valid := by unfold Pad.Valid; decide +kernel

theorem port (a m : Nat) (w : List Bool) (c : Bool) :
    let y := contact a m w c
    y ray=false ∧ y (ray+1)=c ∧ Borrow.Reads y (ray-1) 0 (Borrow.Single.program w) := by
  obtain ⟨h,z⟩ := pad.ready valid a (6*w.length) m (digits (Borrow.Single.program w)) c
  have r := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  exact ⟨r.trans (by cases c<;>decide +kernel),
    (h 1 (by decide)).trans (by cases c<;>decide +kernel),operand z (by simp;omega)⟩

theorem written (a m : Nat) (w : List Bool) (c : Bool) :
    Borrow.Written (contact a m w c) ray 3 1 c w := by
  obtain ⟨e,f,g⟩ := port a m w c
  apply Borrow.Single.report (Borrow.Single.execute g _)
  simp only [readAt,run,Int.natCast_zero,Int.sub_zero,show ray+1-1=ray by omega,e,f]

theorem result (a m : Nat) (w : List Bool) (c : Bool) :
    let x := source a m w c
    let t := date a m w
    let j := ray+↑t
    (∀i (l : i<w.length), run x (t+(3*i+1)) (j-↑(3*i:Nat))=
      (Borrow.result c w)[i]'(by simpa)) ∧
    (run x (t+3*w.length) (j+1-↑(3*w.length:Nat))=true ↔ c=true ∧ Borrow.number w=0) := by
  have h := written a m w c
  dsimp only
  constructor
  · intro i l
    have e := h.bit i l
    rw [contact,later,show ray-↑(3*i:Nat)+↑(date a m w)=ray+↑(date a m w)-↑(3*i:Nat) by omega] at e
    exact e
  have e := h.flag
  rw [contact,later,show ray+↑(1:Nat)-↑(3*w.length:Nat)+↑(date a m w)=
    ray+↑(date a m w)+1-↑(3*w.length:Nat) by omega] at e
  rw [e,Borrow.underflow]

theorem diagnostic (a m : Nat) (w : List Bool) (c b : Bool) :
    let y := contact a m w c
    Borrow.Written (HiddenTile.Relay.put y (ray+1) b) ray 3 1 b w := by
  obtain ⟨h,z⟩ := pad.ready valid a (6*w.length) m (digits (Borrow.Single.program w)) c
  have e : contact a m w c=Borrow.Single.load ray (contact a m w c) c w := by
    change Agree (6*w.length) (Time.west (contact a m w c) ray) (digits (Borrow.Single.program w)) at z
    have g := install z (by simp;omega)
    change contact a m w c=Borrow.setup ray (contact a m w c) _ _ at g
    obtain ⟨s,u,_⟩ := port a m w c
    rw [s,u] at g
    exact g
  dsimp only
  rw [e]
  rw [Borrow.Single.replace]
  exact Borrow.Single.written _ _ _ _

end First
end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
