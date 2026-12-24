import Rule30.CouplerStripeDockSilence
import Rule30.CouplerStripeDockRepeat
import Rule30.CouplerStripeDockGrowth

/-! The same pulse, transfer and controlled exit recur. The
western word also executes commands at unbounded depths. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Program (x : Row) (m N q w : Nat) (r s : Bits) : Prop where
  west : Growing x
  east : Tail x background (edge m w)
  report : ∀a : Nat,
    let y := ray x (cycle m w*a)
    flag y m (date (slot N q))=true ∧
      ∀t,6≤t → t<date (slot N q) → flag y m t=false
  turns : ∀a : Nat,Turns (ray x (cycle m w*a)) m N q r s

variable {p : Code} {r : Bits} {m N q w : Nat}

theorem runProgram (b : bounded p w) (h : First (Relay.tail p 0) (slot N q))
    (a : Period (p 0) m N) :
    Program (field p m) m N q w (p 0) (p (0+1+slot N q)) := by
  have f := reports m h
  refine ⟨growth (wait h) b,east b m,?_,fun j => (execute h a).again (echo b m j)⟩
  intro j
  have g := (echo b m j).flag m
  exact ⟨(g _ (by unfold date;omega)).trans f.1,
    fun t l u => (g t l).trans (f.2 t l u)⟩

theorem active (a : Period r m N) (q : Nat) :
    Program (field (emit r (N*q)) m) m N q (N*q+2) r (true,false) := by
  have h : First (Relay.tail (emit r (N*q)) 0) (slot N q) := marked _ _
  have b : bounded (emit r (N*q)) (N*q+2) := by
    intro j l
    rw [emit,if_neg (by omega),decide_eq_false (by omega)]
  have v := runProgram b h (show Period (emit r (N*q) 0) m N from a)
  rw [show emit r (N*q) (0+1+slot N q)=(true,false) by
    unfold slot;rw [emit,if_neg (by omega),decide_eq_true (by omega)]] at v
  exact v

theorem silentGrowth (r : Bits) (m : Nat) :
    Growing (field (quiet r) m) ∧ Tail (field (quiet r) m) background (edge m 0) := by
  have b : bounded (quiet r) 0 := fun j l => if_neg (by omega)
  exact ⟨growth (p:=quiet r) (always r m 14 (Nat.le_refl _)) b,east b m⟩

end Rule30.WriteChain.Dock
