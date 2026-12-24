import Rule30.CouplerStripeSelectMailboxMeet

/-! The three data bits meet the gate output Q. At the first write C becomes C XOR Q. The resulting bit is used by both remaining records. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def result (q : Bool) (v : Data) := v.c ^^ q
def old (v : Data) := v.e ^^ (!(v.c || v.d))

def Track (r : Nat → Nat → Bool) (q : Bool) (v : Data) : Prop :=
  let w := result q v
  r 15 3=(!v.c) ∧ r 15 4=false ∧ r 15 5=(!q) ∧
  r 16 1=old v ∧ r 16 2=v.d ∧ r 16 3=w ∧ r 16 4=true ∧ r 16 5=q ∧
  r 17 1=(old v ^^ (v.d || w)) ∧ r 17 2=(!v.d) ∧ r 17 3=(!w) ∧ r 17 4=false ∧
  r 18 2=(v.d ^^ w) ∧ r 18 3=w

def packed (q : Bool) (v : Data) (t i : Nat) := (evolve (block q v) t).testBit i

theorem table (q : Bool) (v : Data) : Track (packed q v) q v := by
  cases v
  unfold Track
  decide +revert +kernel

def read (x : Row) (t : Nat) (j : Int) (u i : Nat) := right x (t+u) (j-3+↑i)

theorem transfer {r s : Nat → Nat → Bool} {q : Bool} {v : Data}
    (m : ∀t i : Nat,i+2*t<41 → r t i=s t i) (h : Track s q v) : Track r q v := by
  unfold Track at *
  rw [m 15 3 (by decide),
    m 15 4 (by decide),
    m 15 5 (by decide),
    m 16 1 (by decide),
    m 16 2 (by decide),
    m 16 3 (by decide),
    m 16 4 (by decide),
    m 16 5 (by decide),
    m 17 1 (by decide),
    m 17 2 (by decide),
    m 17 3 (by decide),
    m 17 4 (by decide),
    m 18 2 (by decide),
    m 18 3 (by decide)]
  exact h

theorem receive {x : Row} {a b : Bool} {k : Nat} {v : Data} (h : incoming x a b k v) :
    Track (read x (scan k) (front k)) (Logic.q a b) v := by
  apply transfer _ (table _ _)
  intro t i l
  rw [read,Switch.Register.add]
  exact sound (meet h) t i l

end Rule30.WriteChain.Select.Mailbox
