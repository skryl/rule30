import Rule30.TwoReachFinishCore

/-!
A terminal query on any set of labels after exactly n source
instructions. Use the last one or two instructions as the decision
block. Its initial threshold flags are the actual packet produced
by the preceding paired run.
-/
namespace Rule30.Two.Reach.High.Finish
open Rule30.Two.Feedback.Five (State Device)
open Rule30.Two.Feedback.Five
open Ray (Label Table)
open Register (Reg encode)

variable {m : Nat}

def earlier (n : Nat) := (n-1)/2
def residual (n : Nat) := n-2*earlier n

theorem split (n : Nat) : 2*earlier n+residual n=n ∧ residual n≤2 := by
  unfold residual earlier
  omega

theorem aligned (p : Table m) (s : Ray.State m) (n : Nat) :
    Pair.source p (Pair.atStart p s (earlier n)) (residual n)=Pair.source p s n := by
  obtain ⟨f,g⟩ := split n
  rcases show residual n=0 ∨ residual n=1 ∨ residual n=2 by omega with h|h|h
  · rw [h,Pair.atStart]
    rw [show 2*earlier n=n by omega]
    rfl
  · rw [h,Pair.atStart]
    exact (Pair.forward p s (2*earlier n)).symm.trans
      (congrArg (Pair.source p s) (by omega))
  rw [h]
  have a : 2*(earlier n+1)=n := by omega
  rw [←show Pair.source p s (2*(earlier n+1))=Pair.source p s n by rw [a],Pair.advance]
  rfl

theorem consistent (t : Nat) (p : Table m) (s : Ray.State m) {k : Nat} (h : k≤2) :
    (Pair.source p (toy m t (tag t s) (code t s)) k).pc=(Pair.source p s k).pc := by
  have a := correct t s
  rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
  · exact a.label
  · exact (a.advance p).1.label
  exact ((a.advance p).1.advance p).1.label

def ask (t : Nat) (p : Table m) (n : Nat) (g : Label m → Bool) (j : Nat) (r : Reg) :=
  g (Pair.source p (toy m t j r) (residual n)).pc

def yes (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :=
  g (Pair.source p s n).pc

def origin (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) :=
  code t (Pair.atStart p s (earlier n))

def output (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :=
  ask t p n g (aim t p s (earlier n))

theorem verdict (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :
    output t p s n g (origin t p s n)=yes p s n g := by
  rw [output,origin,ask,aim,consistent _ _ _ (split n).2,aligned,yes]

def bit (b : Bool) : Reg := if b then 0 else 1

def reader (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :=
  stage t p s (earlier n) (fun j r => bit (ask t p n g j r))

def transmit : Device := Device.map (fun s => OutPort.encode (decide (s=0)))

theorem transmitted (b : Bool) :
    transmit.action (encode (bit b))=OutPort.encode b := by
  rw [transmit,Device.apply_map];cases b <;> rfl

def terminal (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :=
  (reader t p s n g).seq transmit

def front (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) := lead t p s (earlier n)

def device (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :=
  (front t p s n).seq (terminal t p s n g)

theorem finish (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool)
    (r : Reg) :
    (terminal t p s n g).action (encode r)=OutPort.encode (output t p s n g r) := by
  rw [terminal,Device.apply_seq,reader,stage_action,transmitted];rfl

theorem action (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :
    (device t p s n g).action (encode (code t s))=OutPort.encode (yes p s n g) := by
  rw [device,Device.apply_seq,front,lead_action,finish]
  exact congrArg OutPort.encode (verdict _ _ _ _ _)

theorem length (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :
    (device t p s n g).cost=price t s.pc (earlier n+1)+10 := by
  rw [device,Device.cost_seq,front,lead_cost,terminal,Device.cost_seq,reader,stage,
    batch_cost,transmit,Device.cost_map,price,Nat.add_assoc]

def halt (p : Table m) (q : Label m) := decide (p q=.halt)

theorem halts (p : Table m) (s : Ray.State m) (n : Nat) :
    yes p s n (halt p)=true ↔ ∃ i, i≤n ∧ stopped p (Pair.source p s i) := by
  rw [yes,halt,decide_eq_true_eq]
  exact Paths.by_horizon p s n

end Rule30.Two.Reach.High.Finish
