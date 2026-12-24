import Rule30.CouplerStripeWeftCompare
import Rule30.CouplerStripeWeftCommit

/-! One comparison can arrive after arbitrarily many returns.
The local pair on every return initializes a full command run. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def initial (old : Bool) : Bits := (!old,false)
def joined (old c : Bool) : Bits := (!(old ^^ c),!c)

def setup (m : Trailer) (ps : Program) (old : Bool) (d a b : Nat) :=
  Bank.encode d a b (pack m ps old)

variable {m : Trailer} {d : Nat} {ps : Program} {old : Bool}

theorem absent (h : Cycle (pack m ps old) (cells m ps) d) (j : Nat) :
    Loaded (view (Bank.idle (pack m ps old)) (Bank.visit d j) m ps) m ps (initial old) := by
  have b := enough m ps
  have e : Bank.ports (Bank.idle (pack m ps old)) (Bank.visit d j)=Dock.pair := by
    rw [Bank.ports,Bank.still _ _ 10 (by decide),Bank.still _ _ 11 (by decide)]
    rfl
  exact enter (fun i l _ => h.cell j i l) old
    ((h.cell _ 8 (by unfold Bank.range;omega)).trans (stored _ _ _).1) _ e

theorem waiting (h : Cycle (pack m ps old) (cells m ps) d)
    (a b j : Nat) (l : j≤Bank.count a b) :
    Loaded (view (setup m ps old d a b) (Bank.visit d j) m ps) m ps (initial old) := by
  have e := (h.pulse a b).waiting _ (h.date a b j l)
  have n := enough m ps
  exact enter (fun i p _ => h.hold a b j l i p) old
    ((h.hold a b j l 8 (by unfold Bank.range;omega)).trans (stored _ _ _).1) _ e

theorem launch (h : Cycle (pack m ps old) (cells m ps) d) (a b : Nat) :
    Loaded (view (setup m ps old d a b) (Bank.endAt d a b) m ps) m ps
      (joined old (Bank.test a b)) := by
  have e := (Bank.result h.1 a b (pack m ps old)).copy
  have n := enough m ps
  have u := h.changed a b 8 (by unfold Bank.range;omega)
  obtain ⟨r,s⟩ := stored m ps old
  rw [Bank.replaceAt,if_pos rfl,r,s,Bool.and_true] at u
  have f := enter (old:=old) (ps:=ps) (m:=m) (fun i p d => by
    rw [h.changed a b i p,Bank.replaceAt,if_neg d]) _ u _ e
  simp only [Bool.or_self] at f
  exact f

theorem signaled (h : Cycle (pack m ps old) (cells m ps) d) (a b : Nat) :
    ∀t<Bank.endAt d a b,run (setup m ps old d a b) t (↑t+11)=true ↔ t+1=Bank.endAt d a b :=
  (Bank.result h.1 a b (pack m ps old)).signal

end Rule30.WriteChain.Weft
