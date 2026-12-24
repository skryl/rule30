import Rule30.CouplerStripeSelectLatchRegister
import Rule30.CouplerStripeSelectLatchEntry

/-! Encode a pending operation without consulting either incoming value. Prepare the remaining data through the common two-tick trace. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def finalPad (y : Row) (i : Int) (r : Op) :=
  Gate.prior y (Gate.literal i (base r)) i (i+↑(10:Nat)) 2

def landing (y : Row) (i : Int) (r : Op) :=
  Gate.prior (finalPad y i r) (Gate.literal i (word r)) i (i+↑(16:Nat)) 8

def build (y : Row) (i : Int) (r : Op) (n : Nat) :=
  Code.rewind (landing y i r) (i+16) (delay n-8)

structure Inlet (x y : Row) (i : Int) (b p : Bool) : Prop where
  lower : Lower x y i
  carry : Carry x i b p

theorem above (y : Row) (i : Int) (r : Op) :
    Shared i (landing y i r) (Gate.literal i (word r)) :=
  Gate.high (j:=i) (Gate.blank i (width r)) (by omega) _ _

theorem spare (y : Row) (i : Int) (r : Op) : Shared (i+16) (landing y i r) blanks := by
  intro k u
  rw [above _ i _ _ (by omega)]
  exact Gate.blank i (width r) k u

theorem restored (y : Row) (i : Int) (r : Op) (n : Nat) :
    right (build y i r n) (delay n-8)=landing y i r :=
  Code.restore (spare y i r) _

variable {x y : Row} {i : Int} {n : Nat} {r : Op} {b p : Bool}

theorem ready (h : Inlet x (build y i r n) (port i n) b p) (l : 0≤i) :
    Match (right x (delay n-8)) i (word r) 16 := by
  have e := large n
  intro k u
  rw [Code.cone h.lower _ _ (by omega) (by unfold port;omega),restored,
    above _ i _ _ (by omega),Gate.cells i _ 16 k u]

theorem future (h : Inlet x (build y i r n) (port i n) b p) :
    Lower (right x (delay n)) (finalPad y i r) i := by
  have e := large n
  intro k l u
  rw [Code.cone h.lower _ _ l (by unfold port;omega)]
  have g := Switch.Register.add (build y i r n) (delay n-8) 8
  rw [show delay n-8+8=delay n by omega,restored] at g
  rw [g]
  exact Gate.low (j:=i) (Gate.blank i (width r)) (by omega) (finalPad y i r) 8 k l u

theorem idle (h : Inlet x (build y i r n) (port i n) b p) (l : 0≤i)
    (t : Nat) (k : Int) (u : i+16≤k) (d : k+2*↑t<port i n) :
    right x t k=false := by
  rw [Code.cone h.lower _ _ (by omega) d]
  have m : Shared (i+16) (build y i r n) blanks := Code.still (spare y i r) _
  rw [m.after _ k u,fixed]
  rfl

end Rule30.WriteChain.Select.Latch
