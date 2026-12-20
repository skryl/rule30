import Rule30.LampStopBorrowSignedProgram
import Rule30.LampStopBorrowTripleStation

/-!
The same program has both an all-time stationary detector for one
execution and a repeating installation with a moving control bit.
The two installations have different temporal supplies.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open Triple (route pack)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round (Stock)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500

open Triple (join weave)
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)

def inputs (p : Program) (u : Tape) := join p.stock.body (weave p.stock.lanes u)
def mount (j : Int) (x : Row) (c : Bool) (u : Tape) := Triple.Chain.supply j x c [] u
def Active (x : Row) (j : Int) (c : Bool) (u : Tape) :=
  ∀n,Port x j c (pack u n)

theorem mounted (j : Int) (x : Row) (c : Bool) (u : Tape) : Active (mount j x c u) j c u :=
  fun n => Triple.Chain.prepared _ _ _ [] u n

theorem finite (p : Program) (u : Tape) (n : Nat) :
    pack (inputs p u) (p.stock.body.length+n)=p.stock.emit (pack u n) := by
  rw [inputs,Triple.Chain.pack_join,Triple.weave_prefix,Stock.emit]

variable {x : Row} {j : Int} {c : Bool} {u : Tape}

theorem Active.start (p : Program) (h : Active x j c (inputs p u)) (n : Nat) :
    Port x j c (p.stock.emit (pack u n)) := by
  rw [←finite];exact h _

theorem Active.complete (p : Program) (h : Active x j c (inputs p u)) :
    Active (run x p.stock.size) (seam p.stock j) (p.eval c) u :=
  fun n => p.through (h.start p n)

theorem Active.write (h : Active x j c u) (b : Bool) :
    Active (put x (j+1) b) j b u :=
  fun n => (h n).write b

theorem Active.control (h : Active x j c u) : x (j+1)=c := (h 0).state

def finish (p : Program) := p.stock.size+1
def launch (p : Program) := Landing.origin (finish p)-offset p.stock
def station (x : Row) (c : Bool) (p : Program) :=
  mount (launch p) x c (inputs p (Landing.post (finish p)))

theorem stationary (x : Row) (c : Bool) (p : Program) :
    Landing.Boundary (station x c p) (finish p) (finish p) (p.eval c) := by
  have a := Active.complete p (mounted (launch p) x c (inputs p (Landing.post (finish p))))
  apply Landing.connect (j:=launch p+offset p.stock) (T:=p.stock.size)
  · intro n
    have e := (a (n+1)).data n (by simp)
    rw [seam,Nat.zero_add,show launch p+offset p.stock-↑p.stock.size-1=
      launch p+offset p.stock-1-↑p.stock.size by omega,later,Triple.pack_get] at e
    exact e
  · have e := (a 0).live
    rw [seam,show launch p+offset p.stock-↑p.stock.size+1=
      launch p+offset p.stock+1-↑p.stock.size by omega,later,Nat.add_zero] at e
    exact e
  · unfold launch Landing.origin finish;omega

theorem alarm (x : Row) (c : Bool) (p : Program) (t : Nat) :
    detector.fires (run (station x c p) t) ↔
      t=Grid.Revisit.PhaseCounter.Dock.date (finish p) ∧ p.eval c=true :=
  (stationary x c p).detect (k:=0) rfl t

theorem exterior (x : Row) (c : Bool) (p : Program) :
    Past (station x c p) (Landing.limit (finish p) (finish p)) ∧
      ∀i,launch p+1<i → station x c p i=x i := by
  refine ⟨(stationary x c p).past,?_⟩
  intro i l
  rw [station,mount,Triple.Chain.supply,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

end Rule30.LampStop.Borrow.Signed
