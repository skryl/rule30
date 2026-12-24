import Rule30.CouplerStripeSelectBankDispatchPlay
import Rule30.CouplerStripeSelectBankDispatchTransition

/-! An autonomous triangular machine on any requested
number of commands. A path through the actual first emissions of
the successive triggers gives an invariant at every step. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)

attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index adjustment update build atLoad

def run (v : Word) : Nat → Word
  | 0 => v
  | k+1 =>
    let w := run v k
    fun i => w i ^^ update i w

variable {x : Row} {s t n : Nat} {w v : Word} {q : Bool}

theorem machine (h : installed x s n w q) (b : 2≤n) (l : s+interval n≤t)
    (p : Cascade.Start x s t) (e : ∀i,i≤n → Cascade.command x s t i=v i) (k : Nat) :
    Cascade.Start x s (t+4*k) ∧
    ∀i,i≤n → Cascade.command x s (t+4*k) i=run v k i := by
  induction k with
  | zero => exact ⟨p,e⟩
  | succ k ih =>
    have a := cycle h b (t:=t+4*k) (by omega) ih.1
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine ⟨a.1,fun i d => ?_⟩
    have f : update i (Cascade.command x s (t+4*k))=update i (run v k) :=
      fixed (fun _ c => ih.2 _ (by omega))
    rw [a.2 i d,f,ih.2 i d,run]

theorem execute (xs : List Op) (n : Nat) (v : Word) (z : Bool) (b : 2≤n) (k : Nat) :
    let x := build xs n v z
    let s := atLoad xs n
    let t := start xs n 0+4*k
    let y := run (output xs n v z) k
    Cascade.Start x s t ∧ ∀i,i≤n →
      Cascade.command x s t i=y i ∧
      Relay.Fire x (tap i) (Cascade.leave x s t i) (y i) := by
  have h := initial xs n v z
  obtain ⟨p,e⟩ := play xs n v z b 0
  have m := (schedule (atLoad xs n) n).1
  obtain ⟨a,c⟩ := machine h b (v:=output xs n v z) (t:=start xs n 0)
    (by unfold start;omega) p (fun i d => (e i d).2.1) k
  refine ⟨a,fun i d => ⟨c _ d,?_⟩⟩
  have g := Cascade.emitsAt (loaded h b) (start xs n 0+4*k) i
  rw [position h d,c i d] at g
  exact g

end Rule30.WriteChain.Select.Bank.Dispatch
