import Rule30.CouplerStripeBankResult
import Rule30.CouplerStripeWeftMachine

/-! A finite western data bank sends its first bit through a
controlled XOR before serial processing. The bank includes the entire
input cone for the remaining commands and the countdown trailer. -/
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

def delta (m : Trailer) (ps : Program) := 8-endAt m (code ps)
def cells (m : Trailer) (ps : Program) := pin m.count+1+2*(code ps).length-m.side.toNat

def pack (m : Trailer) (ps : Program) (old : Bool) : Row := fun i =>
  if i<10-↑(cells m ps) then false else
  if i=8 then old else if i=9 then true else chain m (code ps) (i-delta m ps)

def view (x : Row) (t : Nat) (m : Trailer) (ps : Program) := offset (ray x t) (delta m ps)

theorem physical (x : Row) (t : Nat) (m : Trailer) (ps : Program) (d : Nat) (i : Int) :
    run (view x t m ps) d i=run x (t+d) (i+delta m ps+↑t) := by
  rw [view,Stripe.offsetRun,ray,Stripe.offsetRun,run_add]
  rfl

theorem enough (m : Trailer) (ps : Program) : 2≤cells m ps := by
  rw [cells,Splice.position];cases m.side <;> simp [Bool.toNat] <;> omega

theorem stored (m : Trailer) (ps : Program) (old : Bool) :
    pack m ps old 8=old ∧ pack m ps old 9=true := by
  have u := enough m ps
  rw [pack,pack,if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by decide),if_pos rfl]
  exact ⟨rfl,rfl⟩

variable {x : Row} {t : Nat} {m : Trailer} {ps : Program} {old : Bool}

theorem enter (a : ∀i,Bank.range (cells m ps) i → i≠8 → ray x t i=pack m ps old i)
    (u : Bool) (b : ray x t 8=u) (k : Bits) (c : Bank.ports x t=k) :
    Loaded (view x t m ps) m ps (!u,!(k.1 || k.2)) := by
  have r := enough m ps
  constructor
  · intro i l e
    have w : Bank.range (cells m ps) (i+delta m ps) := by
      unfold Bank.range delta cells endAt
      unfold endAt at e
      rw [Splice.position] at e ⊢
      cases u : m.side <;> simp [u,Bool.toNat] at e ⊢ <;> omega
    have j : i+delta m ps<8 := by unfold delta;omega
    rw [view,offset,a _ w (by omega),pack,if_neg (by have g := w.1;omega),
      if_neg (by omega),if_neg (by omega),Int.add_sub_cancel]
  · rw [view,offset,show endAt m (code ps)+1+delta m ps=9 by unfold delta;omega,
      a _ (by unfold Bank.range;omega) (by decide)]
    exact (stored _ _ _).2
  rw [input,view,offset,offset,offset,
    show endAt m (code ps)+delta m ps=8 by unfold delta;omega,
    show endAt m (code ps)+2+delta m ps=10 by unfold delta;omega,
    show endAt m (code ps)+3+delta m ps=11 by unfold delta;omega,
    b,(Prod.mk.inj c).1,(Prod.mk.inj c).2]

end Rule30.WriteChain.Weft
