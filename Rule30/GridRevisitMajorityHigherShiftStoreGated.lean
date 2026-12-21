import Rule30.GridRevisitMajorityHigherShiftStorePins
import Rule30.GridRevisitMajorityHigherShiftStoreBeacon

/-!
Two independent initial pins, repeated physical operand reads,
and a fixed all-time alarm for NAND. At any chosen repetition
the first operand controls whether changing the other one
reverses the future stationary report.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Tape)
open LampStop.Borrow.Landing (Boundary wire limit)
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option Elab.async false

theorem delayed (i n : Nat) (f : Tape) : delay (i+n) f=delay i (delay n f) := by
  induction i with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,delay,ih];rfl

theorem Held.visit {x : Row} {p : Int} {g u : Bool} {n i : Nat} {f : Tape}
    (h : Held x p g u (delay n f)) (e : i<n) :
    Visible (run x (16*i+6)) (p-↑(16*i:Nat)-6) g u (delay (n-i-1) f) := by
  rw [show n=i+(n-i-1+1) by omega,delayed,show delay (n-i-1+1) f=prepend six (prepend ten (delay (n-i-1) f)) by rfl] at h
  rw [run_add]
  exact reveal h.wait

namespace Gated
open Rule30.Grid.Revisit.PhaseCounter

def deadline (n : Nat) := 297+16*n
def origin (n : Nat) := Dock.port (deadline n)+208+↑(16*n:Nat)
def onward (n : Nat) := load (wire (deadline n) [])
def board (n : Nat) (g u : Bool) := bareRow (origin n) g u (delay n (onward n))
def alarm (n : Nat) := Dock.date (deadline n)
def tick (i : Nat) := 152+16*i
def position (n i : Nat) := origin n-↑(tick i)
def cut (n i : Nat) (g u : Bool) := run (board n g u) (tick i)

theorem pins (n : Nat) (g u : Bool) :
    board n g u (origin n+1)=g ∧ board n g u (origin n-17)=u ∧
      ∀i>origin n+1,board n g u i=false := sources ..

theorem fixed (n : Nat) (g u a b : Bool) (i : Int)
    (l : i≠origin n+1) (e : i≠origin n-17) : board n g u i=board n a b i :=
  Fan.fixed _ _ _ _ _ _ _ l e

theorem reached (n : Nat) (g u : Bool) :
    Boundary (board n g u) (deadline n) (deadline n) (!(g && u)) := by
  have a := (installed (origin n) g u (delay n (onward n))).fire
  rw [←run_add,show origin n-146-↑(16*n:Nat)-62=Dock.port (deadline n) by unfold origin;omega] at a
  have c := Word.before ((Word.plan (v:=[]) a).reached (by simp [LampStop.Borrow.Script.ticks]))
  rw [show 146+(16*n+150)+(LampStop.Borrow.Script.ticks []+1)=deadline n by
    rw [deadline,show LampStop.Borrow.Script.ticks []=0 by rfl];omega] at c
  exact c

theorem stationary (n : Nat) (g u : Bool) :
    Past (board n g u) (limit (deadline n) (deadline n)) ∧
      ∀s,detector.fires (run (board n g u) s) ↔ s=alarm n ∧ (g && u)=false := by
  have a := reached n g u
  refine ⟨a.past,fun s=>?_⟩
  rw [a.detect (k:=0) rfl,Nat.add_zero,alarm]
  cases g <;> cases u <;> simp

variable {n i : Nat}

theorem visible (e : i<n) (g u : Bool) :
    Visible (cut n i g u) (position n i) g u (delay (n-i-1) (onward n)) := by
  have a := (installed (origin n) g u (delay n (onward n))).visit e
  rw [←run_add,show 146+(16*i+6)=tick i by unfold tick;omega,
    show origin n-146-↑(16*i:Nat)-6=position n i by unfold position tick;omega] at a
  exact a

theorem operands (e : i<n) (g u : Bool) :
    cut n i g u (position n i+1)=g ∧ cut n i g u (position n i+89)=u :=
  (visible e g u).values

theorem changed (e : i<n) (g u : Bool) (s : Nat) :
    let z := interrupt (cut n i g u) (position n i)
    detector.fires (run z s) ↔ s+tick i=alarm n ∧ (g && !u)=false := by
  have a := (visible e g u).change.fire
  rw [show position n i-72-↑(16*(n-i-1):Nat)=Dock.port (deadline n) by
    unfold position origin tick;omega] at a
  have c := Word.before ((Word.plan (v:=[]) a).reached (by simp [LampStop.Borrow.Script.ticks]))
  rw [show LampStop.Borrow.Script.ticks []=0 by rfl] at c
  have d := c.detect (k:=tick i) (by unfold deadline tick;omega) s
  cases g <;> cases u <;> simpa [LampStop.Borrow.Script.value,alarm] using d

end Gated
end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
