import Rule30.ForwardLoomBobbinScaleFlow

/-! A cubic-size controller for two arbitrary phase histories and
an arbitrary continuation. A passive payload waits at cursor four.
The activation sweeps consume the additional ones accumulated there. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Drift
open Action (act below)
set_option Elab.async false

def flat (n : Nat) : Tape := List.replicate n 4
def ones (n : Nat) : Tape := List.replicate n 1
def shifts (n : Nat) : Tape := List.replicate n 3

def Sends (s u t v : Tape) := act u s=t ∧ below u s=v
def Wait (n : Nat) (u v : Tape) := Sends (flat n) u (flat n) v

variable {a b s t u v x y : Tape} {p q : Digit} {n : Nat}

theorem Sends.join (h : Sends s u t v) (g : Sends t x a y) :
    Sends s (u++x) a (v++y) := by
  unfold Sends
  rw [Action.append,below.product,h.1,h.2,g.1,g.2]
  exact ⟨rfl,rfl⟩

theorem Sends.thenRun (h : Sends s u t v) (g : Sends a v b y) :
    Sends (s++a) u (t++b) y := by
  unfold Sends
  rw [Action.extend,below.append,h.1,h.2,g.1,g.2]
  exact ⟨rfl,rfl⟩

theorem Sends.row (e : send p u=⟨q,v⟩) : Sends [p] u [q] v := by
  rw [Sends,act,below,e]
  exact ⟨rfl,rfl⟩

theorem Sends.empty (s : Tape) : Sends s [] s [] := by
  refine ⟨Action.none _,?_⟩
  induction s with
  | nil => rfl
  | cons p s ih => exact ih

theorem Wait.join (h : Wait n u v) (k : Wait n x y) : Wait n (u++x) (v++y) :=
  Sends.join h k

theorem flat.add (n m : Nat) : flat (n+m)=flat n++flat m :=
  List.replicate_append_replicate.symm

theorem first (k : Nat) : send 4 (ones k)=⟨4,ones k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ones,List.replicate_succ,send.cons]
    change pre [1] (send 4 (ones k))=_
    rw [ih];rfl

theorem second (k : Nat) : send 1 (ones k)=⟨1,shifts k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ones,List.replicate_succ,send.cons]
    change pre [3] (send 1 (ones k))=_
    rw [ih];rfl

theorem moved (p : Digit) (k : Nat) : send p (shifts k)=⟨p+phase k,[]⟩ := by
  induction k generalizing p with
  | zero => rw [show p+phase 0=p by decide +revert];rfl
  | succ k ih =>
    rw [shifts,List.replicate_succ,send.cons]
    change send (p+1) (shifts k)=_
    rw [ih,phase.add,show p+1+phase k=p+(phase k+1) from
      (show ∀i j : Digit,i+1+j=i+(j+1) by decide) _ _]

theorem hold (n k : Nat) : Wait n (ones k) (ones k) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Wait,flat.add]
    exact Sends.thenRun ih (Sends.row (first k))

end Rule30.ForwardLoom.Bobbin.Fifo.Drift
