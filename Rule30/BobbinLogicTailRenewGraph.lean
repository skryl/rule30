import Rule30.BobbinLogicTailRenew

/-! A support test for a controller section under two input histories.
Each history has its own wait position and may wait for a different
number of pairs. At each step both flanks and the exit phases are free. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew.Graph
open Action (below)
open Ages.Fold (root image SendsTo translate)
open Base25.Switch (wait)
set_option Elab.async false

structure Lane where
  first : Digit
  pre : Tape
  post : Tape

def history (p : Lane) (q : Nat) := p.first::(p.pre++wait q++p.post)
def before (p : Lane) (w : Tape) := below (Normal.move p.first w) p.pre
def result (p : Lane) (q : Nat) (w : Tape) :=
  below (before p w) (wait q++(p.post++[0]))

def arm (b : Bool) : Lane := ⟨Renew.first b,fixed b,[1]⟩

theorem base25 (b : Bool) (q : Nat) :
    history (arm b) q=Base25.Switch.output (some b) q := by
  cases b <;> rfl

theorem normalized (p : Lane) (q : Nat) (c : Tape) :
    image (below c (history p q))=result p q (image c) := by
  change below (below c (history p q)) [0]=_
  rw [←Action.below.append,history,List.cons_append,List.append_assoc,
    List.append_assoc,below,translate,Action.below.append]
  rfl

theorem survives {p : Lane} {q : Nat} {c r s t e : Tape}
    (h : SendsTo (history p q) c e (s++r++t)) :
    inside (image r) (result p q (image c)) := by
  rw [←normalized,h.2.value]
  refine ⟨root s,image s,(send (root (s++r)) t).ones,?_⟩
  have j : image (s++r)=image s++Normal.move (root s) (image r) := by
    unfold image root
    rw [send.append,translate (send 0 s).write r]
    rfl
  rw [image,send.append]
  exact congrArg (· ++ (send (root (s++r)) t).ones) j

/-- A candidate can have different successors on each branch.
The set of admissible waits can include all natural numbers. -/
def viable (X : Bool → Lane) (Q : Bool → Nat → Prop) (ok : Tape → Prop) :
    Nat → Tape → Prop
  | 0,w => ok w
  | n+1,w => ok w ∧ ∀b,∃q v,Q b q ∧ viable X Q ok n v ∧ inside v (result (X b) q w)

/-- Removing unsupported vertices never removes a controller from a
closed network. No bound on the size of the network is needed. -/
theorem persists (X : Bool → Lane) (Q : Bool → Nat → Prop) (ok A : Tape → Prop)
    (size : ∀c,A c → ok (image c))
    (closed : ∀c,A c → ∀b,∃q e s r t,Q b q ∧ A r ∧ SendsTo (history (X b) q) c e (s++r++t))
    (n : Nat) {c : Tape} (h : A c) : viable X Q ok n (image c) := by
  induction n generalizing c with
  | zero => exact size c h
  | succ n ih =>
    refine ⟨size c h,fun b => ?_⟩
    obtain ⟨q,e,s,r,t,w,a,u⟩ := closed _ h b
    exact ⟨q,image r,w,ih a,survives u⟩

private theorem applyWait (v : Tape) (i k : Nat) :
    below v (wait (i+k))=below (below v (wait i)) (wait k) := by
  rw [wait,Action.rep.add,Action.below.append]
  rfl

/-- Only exact recurrence of the whole pre-suffix word warrants
terminating a wait search. -/
theorem periodic {p : Lane} {w : Tape} {i j : Nat} (lt : i<j)
    (same : below (before p w) (wait i)=below (before p w) (wait j)) (q : Nat) :
    ∃k,k<j ∧ result p q w=result p k w := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases l : q<j
    · exact ⟨q,l,rfl⟩
    obtain ⟨k,u,e⟩ := ih (i+(q-j)) (by omega)
    refine ⟨k,u,Eq.trans ?_ e⟩
    rw [result,result,Action.below.append _ (wait q),Action.below.append _ (wait (i+(q-j))),
      applyWait _ i,same,
      ←applyWait,show j+(q-j)=q by omega]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew.Graph
