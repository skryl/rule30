import Rule30.TrackSpoolFiveRead

/-! The third dependent sweep. In the one- and two-cold cases
the global phase starts low, yielding zero runs throughout. In
the other cases the phase starts high and a single exceptional
write (if present) flips that phase. The result is exactly the
all-live bit of the final panel. -/
namespace Rule30.TrackSpool.Five.Third
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def low (n : Nat) (p : Bool) (u : Count) (b : Bool) : Word :=
  if b then match u with
    | .zero | .four => Choice.zeros (if p then n*4 else n)
    | .one | .three => Choice.zeros (n/4)
    | .two => Choice.zeros n
  else []

def branch (n : Nat) (p q : Bool) : Rule := if q then output n p else low n p
def line (n : Nat) (bs : Word) :=
  let f := Count.zero.finish bs
  emit (branch n f.p f.second) .zero bs

variable {u v : Count} {n d : Nat} {bs : Word}

theorem item (l : n%8=0) (u : Count) (b : Bool) (w : u.valid b)
    (a : (u.move b).val≤v.val) (e : v.second=false) :
    machine.walk false false (action n v.p u b)=(false,low n v.p u b) := by
  have g : machine.walk false false (Choice.zeros (n/2))=(false,Choice.zeros (n/4)) := by
    have h := Second.zeroWalk (n/4) false false
    rw [show n/4*2=n/2 by omega] at h
    exact h
  have q : v=.one ∨ v=.two := by cases v <;> simp [Count.second] at *
  rcases q with rfl|rfl <;> cases u <;> cases b <;>
    simp [Count.valid,Count.p,Count.odd,Count.move,Count.next,Count.val,action,low] at w a ⊢ <;>
    first | rfl | exact Lanes.plain _ | exact Second.zeroWalk _ _ _ | exact g | contradiction

theorem down (l : n%8=0) (h : u.fits bs) (e : (u.finish bs).second=false) :
    machine.walk false false (emit (action n (u.finish bs).p) u bs)=
      (false,emit (low n (u.finish bs).p) u bs) := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨a,t⟩ := Count.parts h
    have g : (u.move b).val≤(u.finish (b::bs)).val := by
      rw [Count.finish,Count.amount t];omega
    rw [emit,Weave.Machine.append,item l u b a g e]
    dsimp only
    rw [Count.finish,ih t e,emit]

theorem walk (l : n%8=0) (h : Count.fits .zero bs) :
    let f := Count.zero.finish bs
    machine.turn (f.second,emit (action n f.p) .zero bs)=(f.clear,line n bs) := by
  let f := Count.zero.finish bs
  have endBit : f.second=true → third f.p f=f.clear := by
    generalize f=v;cases v <;> decide
  have lowBit : f.second=false → f.clear=false := by
    generalize f=v;cases v <;> decide
  change machine.turn (f.second,emit (action n f.p) .zero bs)=
    (f.clear,emit (branch n f.p f.second) .zero bs)
  rw [branch]
  cases e : f.second
  · rw [if_neg Bool.false_ne_true,lowBit e]
    exact down l h e
  rw [if_pos rfl,←endBit e]
  exact visit h true (third f.p) (round l f.p)

theorem epoch (l : 0<d) (h : Count.fits .zero bs) :
    Code.epoch (Depth.source d bs) (2*d+8)=Weave.start table
      ((Count.zero.finish bs).clear,line (Depth.maximum d) bs) := by
  rw [show 2*d+8=2*d+6+1+1 by omega,Code.epoch,Code.epoch,Five.second d h,
    Weave.first,Weave.second]
  change Weave.start _ (Weave.turn machine.compile _)=_
  rw [Weave.Machine.exactly,walk (eight l) h]

end Rule30.TrackSpool.Five.Third
