import Rule30.TrackSpoolShift

/-! Project the detailed tape onto its surviving cold singletons.
Each deleted block consists of a repeated pair, with a power-of-two
divisibility budget. One complete turn costs one unit of that budget
and preserves exactly the carry and the singleton transitions. -/
namespace Rule30.TrackSpool.Skeleton
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def copies (p v : Bool) := if p && v then 4 else 1
def chunk (p v : Bool) (m : Nat) := many [!p && v,v] (m*copies p v)

theorem group (p q a b : Bool) (n : Nat) :
    machine.walk p q (many [a,b] (n*2))=(q,chunk p (if q then b else a) n) := by
  have g : machine.walk p q [a,b,a,b]=(q,chunk p (if q then b else a) 1) := by
    cases p <;> cases q <;> cases a <;> cases b <;> rfl
  induction n with
  | zero => rw [chunk,Nat.zero_mul,Nat.zero_mul];rfl
  | succ n ih =>
    rw [Nat.succ_mul,show many [a,b] (n*2+2)=[a,b,a,b]++many [a,b] (n*2) from rfl,
      Weave.Machine.append,g]
    dsimp only
    rw [ih,chunk,chunk,chunk,Nat.succ_mul n]
    cases p <;> cases (if q then b else a) <;> rfl

/-- The detailed word and the remaining cold singletons. If the
last global phase was high, every repeated pair starts with zero. -/
inductive Track (i : Nat) (last : Bool) : Word → Word → Prop where
  | nil : Track i last [] []
  | cold {w z : Word} : Track i last w z → Track i last (false::w) (false::z)
  | run {w z : Word} (a b : Bool) (m : Nat) :
      (last=true → a=false) → Track i last w z →
      Track i last (many [a,b] (2^i*m) ++ w) z

variable {i j : Nat} {last : Bool} {w z : Word}

theorem Track.walk (h : Track (i+1) last w z) (p q : Bool) :
    (machine.walk p q w).1=(machine.walk p q z).1 ∧
    Track i p (machine.walk p q w).2 (machine.walk p q z).2 := by
  induction h generalizing q with
  | nil => exact ⟨rfl,.nil⟩
  | cold _ ih =>
    have g := ih (!q)
    cases q
    · cases p <;> exact ⟨g.1,g.2.cold⟩
    cases p <;> exact g
  | run a b m _ _ ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm,Weave.Machine.append,group]
    dsimp only
    rw [chunk,Nat.mul_assoc]
    exact ⟨(ih q).1,.run _ _ _ (by simp_all) (ih q).2⟩

theorem Track.turn (h : Track (i+1) last w (Shift.queue j).2) :
    let s := machine.turn ((Shift.queue j).1,w)
    s.1=(Shift.queue (j/2)).1 ∧ Track i (Shift.queue j).1 s.2 (Shift.queue (j/2)).2 := by
  rw [←Shift.step]
  exact h.walk _ _

theorem erase (b : Bool) (m : Nat) :
    machine.walk false false (many [false,b] m)=(false,Choice.zeros m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [many,Weave.Machine.append,
      show machine.walk false false [false,b]=(false,[false]) by cases b <;> rfl]
    dsimp only
    rw [ih];rfl

theorem Track.erase (h : Track i true w []) :
    ∃n,machine.walk false false w=(false,Choice.zeros n) := by
  generalize e : ([] : Word)=z at h
  induction h with
  | nil => exact ⟨0,rfl⟩
  | cold => contradiction
  | run a b m l _ ih =>
    obtain ⟨n,t⟩ := ih e
    rw [l rfl,Weave.Machine.append,Skeleton.erase]
    dsimp only
    rw [t]
    exact ⟨_,congrArg (Prod.mk false) (Lanes.extend _ _ _)⟩

end Rule30.TrackSpool.Skeleton
