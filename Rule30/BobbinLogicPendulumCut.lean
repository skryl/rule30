import Rule30.BobbinLogicPendulum

/-! Rotate a cut by one genuine sweep on its left half. Up to and
including the first discrepancy the error is exactly the jump of
the whole unrotated word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
open Branch (jump sec)
set_option Elab.async false

structure Cut where
  p : Digit
  left : Tape
  right : Tape

namespace Cut

def whole (x : Cut) := x.left++x.right
def exit (x : Cut) := (send x.p x.left).write

def state (x : Cut) : State := ⟨x.exit,x.right++sec x.left x.p⟩

def step (x : Cut) : Cut := ⟨x.p,sec x.left x.p,sec x.right x.exit⟩

def roll (x : Cut) : Nat → Cut
  | 0 => x
  | t+1 => step (roll x t)

def clock (x : Cut) (t : Nat) := (roll x t).exit

theorem step.whole (x : Cut) : x.step.whole=sec x.whole x.p := by
  change sec x.left x.p++sec x.right x.exit=sec (x.left++x.right) x.p
  unfold sec
  rw [send.append];rfl

theorem roll.p (x : Cut) (t : Nat) : (roll x t).p=x.p := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem roll.left (x : Cut) (t : Nat) : (roll x t).left=iterate x.p x.left t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change sec (roll x t).left (roll x t).p=_
    rw [ih,roll.p,iterate]

theorem roll.whole (x : Cut) (t : Nat) : (roll x t).whole=iterate x.p x.whole t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [roll,step.whole,roll.p,ih,iterate]

theorem clock.eq (x : Cut) (t : Nat) :
    x.clock t=(send x.p (iterate x.p x.left t)).write := by
  rw [clock,exit,roll.p,roll.left]

theorem middle (x : Cut) : (send x.exit x.right).write=x.p+jump x.whole := by
  rw [show (send x.exit x.right).write=(send x.p x.whole).write by
    rw [whole,send.append];rfl]
  exact Affine.endAt ..

theorem move (x : Cut) (h : jump x.whole=0) : turn x.state=x.step.state := by
  change send x.exit (x.right++sec x.left x.p)=_
  rw [send.append,x.middle,h,show ∀i : Digit,i+0=i by decide];rfl

theorem shift (x : Cut) :
    (turn x.state).write=x.step.exit+jump x.whole := by
  change (send x.exit (x.right++sec x.left x.p)).write=_
  rw [send.append]
  change (send (send x.exit x.right).write (sec x.left x.p)).write=
    (send x.p (sec x.left x.p)).write+jump x.whole
  rw [x.middle,Affine.endAt,Affine.endAt]
  exact (show ∀i j k : Digit,i+j+k=i+k+j by decide) _ _ _

variable {x : Cut} {t : Nat}

theorem actual (h : Steady x.p x.whole t) :
    turns x.state t=(x.roll t).state := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [turns,ih (h.earlier (Nat.le_succ _)),roll]
    exact move _ (by rw [roll.whole];exact h _ (Nat.lt_succ_self _))

theorem next (h : Steady x.p x.whole t) :
    (turns x.state (t+1)).write=x.clock (t+1)+delta x.p x.whole t := by
  rw [turns,actual h,shift,roll.whole]
  rfl

theorem agrees (x : Cut) (t : Nat) :
    (∀i,i≤t → (turns x.state i).write=x.clock i) ↔ Steady x.p x.whole t := by
  constructor
  · intro a
    rcases first x.p x.whole t with h|⟨u,d,l,g⟩
    · exact h
    have r := a (u+1) l
    rw [next (x:=x) g.1,g.2.1] at r
    exact (g.2.2 ((show ∀i j : Digit,i+j=i → j=0 by decide) _ _ r)).elim
  intro h i l
  rw [actual (x:=x) (h.earlier l)];rfl

end Cut
end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
