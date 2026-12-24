import Rule30.CouplerStripeSelectBankLatchTable
import Rule30.CouplerStripeSelectBankLatchUpdate

/-! At some phase of the four-tick clock an odd number
of lower latch words require an actual toggle. The counted pulse
is visible in four cells of a single frame. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word Table parity linear tab atWord offset telescope)
open Cascade (index settledAt)
attribute [local irreducible] Carrier.ray index

def policy (x : Row) (s n t : Nat) (w : Word) :=
  action x (index x s n) (pick x s t w n)

def changesAt (x : Row) (s n t : Nat) : Table := fun w => (policy x s n t w).2

variable {x : Row} {s t n : Nat}

theorem sum (h : Installed x s) (l : settledAt x s n≤t) :
    let f := state x (index x s n)
    parity n (changesAt x s n t)=(tab x t n f ^^ tab x (t+1) n f) := by
  dsimp only
  change parity n (fun w => toggle x (index x s n) (pick x s t w n))=_
  rw [enumeration,offset,tab,tab,tab,←linear]
  congr 1
  funext w
  have a : t≤atWord x t n w := Nat.le_add_right _ _
  have g := live h n
  rw [clock g.active (by unfold settledAt at l;omega)]
  exact (show ∀a b : Bool,b=(a ^^ (a ^^ b)) by decide) _ _

theorem odd (h : Installed x s) (l : settledAt x s n≤t) :
    ∃d,d<4 ∧ parity n (changesAt x s n (t+d))=true := by
  let f := state x (index x s n)
  have y : f (t+interval n)=(!f t) := complement h l
  have b : (tab x t n f ^^ tab x (t+4) n f)=true := by
    rw [offset,tab,tab,←linear,telescope]
    change (f t ^^ f (t+interval n))=true
    rw [y]
    exact (show ∀r : Bool,(r ^^ !r)=true by decide) _
  apply Classical.byContradiction
  intro bad
  have e (i : Nat) (c : i<4) : tab x (t+i) n f=tab x (t+i+1) n f := by
    apply (show ∀a b : Bool,(a ^^ b)≠true → a=b by decide)
    rw [←sum h (by omega : settledAt x s n≤t+i)]
    exact fun v => bad ⟨i,c,v⟩
  have r : tab x t n f=tab x (t+4) n f :=
    (e 0 (by decide)).trans ((e 1 (by decide)).trans ((e 2 (by decide)).trans (e 3 (by decide))))
  rw [r,Bool.xor_self] at b
  contradiction

end Rule30.WriteChain.Select.Bank.Latch
