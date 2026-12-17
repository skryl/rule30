import Rule30.BobbinLogicRadix

/-! At the first effective shift, the repeated data partition into
groups of five. All groups have exactly the same output independently
of the remainder. The next write cursor distinguishes all five choices. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (rep)
open Branch (sec Quiet jump)
open Energy (threes mass)
set_option Elab.async false

theorem jumpCopies (w : Tape) (n : Nat) : jump (rep w n)=phase n*jump w := by
  induction n with
  | zero => exact (show ∀d : Digit,0=phase 0*d by decide) _
  | succ n ih =>
    rw [Action.rep.back,Branch.joinJump,ih,phase.add]
    exact (show ∀i d : Digit,i*d+d=(i+1)*d by decide) _ _

theorem fiveQuiet (w : Tape) : Quiet (rep w 5) :=
  transparent.mpr (by rw [jumpCopies];exact (show ∀d : Digit,phase 5*d=0 by decide) _)

def cluster (x : Register) := sec (rep x.block 5) (entry x)

def residual (x : Register) (d : Digit) :=
  send (entry x) (rep x.block d.val++x.right)

def branch (x : Register) (d : Digit) : Register :=
  ⟨(residual x d).write,sec x.left x.write,cluster x,(residual x d).ones⟩

theorem divided (x : Register) (m : Nat) (d : Digit) :
    turn (input x (5*m+d.val))=input (branch x d) m := by
  change send x.write (x.left++rep x.block (5*m+d.val)++x.right)=_
  rw [Action.rep.add,Action.rep.mul,List.append_assoc,List.append_assoc,
    send.append,send.append,((fiveQuiet x.block).rep m) _]
  change pre (sec x.left x.write)
    (pre (sec (rep (rep x.block 5) m) (entry x)) (residual x d))=_
  rw [Branch.sec.rep (fiveQuiet _) m,←pre.assoc]
  rfl

theorem write (x : Register) (d : Digit) :
    (branch x d).write=entry x+(d*jump x.block+jump x.right) := by
  change (send (entry x) (rep x.block d.val++x.right)).write=_
  rw [Affine.endAt]
  change entry x+jump (rep x.block d.val++x.right)=_
  rw [Branch.joinJump,jumpCopies,show phase d.val=d by decide +revert]

theorem separate {x : Register} (a : ¬Quiet x.block) (u v : Digit) :
    (branch x u).write=(branch x v).write ↔ u=v := by
  have p := fun z => a (transparent.mpr z)
  rw [write,write]
  have c (i j k : Digit) : i+j=i+k ↔ j=k := by decide +revert
  have b (i j k : Digit) : j+i=k+i ↔ j=k := by decide +revert
  rw [c,b]
  exact (show ∀d j k : Digit,d≠0 → (j*d=k*d ↔ j=k) by decide) _ _ _ p

variable {x : Register} {t : Nat}

theorem Fires.transition (a : Fires x t) (m : Nat) (d : Digit) :
    turns (input x (5*m+d.val)) (t+1)=input (branch (orbit x t) d) m := by
  rw [turns,a.1.actual,divided]

theorem Fires.radix (a : Fires x t) (n : Nat) :
    turns (input x n) (t+1)=input (branch (orbit x t) (phase n)) (n/5) := by
  have e : 5*(n/5)+(phase n).val=n :=
    (Nat.add_comm ..).trans (Nat.mod_add_div n 5)
  have h := a.transition (n/5) (phase n)
  rwa [e] at h

theorem Fires.distinct (a : Fires x t) (m n : Nat) :
    (turns (input x m) (t+1)).write=(turns (input x n) (t+1)).write ↔ m%5=n%5 := by
  rw [a.radix,a.radix]
  change (branch (orbit x t) (phase m)).write=(branch (orbit x t) (phase n)).write ↔ _
  rw [separate a.2]
  exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
