import Rule30.TrackSpoolFiveOrbit

/-! The next two turns through four exceptional positions. Before the
third and fourth zeros the first phase repeats, but the incoming
second phase is reversed. Every word below is the literal source
word in arrival order. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Count
def fits (u : Count) (bs : Word) := u.val+bs.count false≤4
def valid (u : Count) (b : Bool) := u≠.four ∨ b=true
def finish (u : Count) : Word → Count
  | [] => u
  | b::bs => finish (u.move b) bs
def p (u : Count) := !u.odd
def q (p : Bool) : Count → Bool
  | two | three => !p
  | _ => p

variable {u : Count} {b : Bool} {bs : Word}
theorem parts (h : u.fits (b::bs)) : u.valid b ∧ (u.move b).fits bs := by
  cases u <;> cases b <;> simp [fits,val,valid,move,next] at * <;> omega

theorem phase (u : Count) (b : Bool) : (u.move b).p=if b then u.p else !u.p := by
  cases u <;> cases b <;> rfl

theorem last (n : Nat) (bs : Word) :
    (label n).finish bs=label (n+bs.count false) := by
  induction bs generalizing n with
  | nil => simp [finish]
  | cons b bs ih =>
    rw [finish,step,ih]
    cases b <;> simp <;> congr 1 <;> omega

theorem total (bs : Word) : Count.zero.finish bs=label (bs.count false) := by
  simpa using last 0 bs

theorem amount (h : u.fits bs) : (u.finish bs).val=u.val+bs.count false := by
  induction bs generalizing u with
  | nil => simp [finish]
  | cons b bs ih =>
    obtain ⟨a,t⟩ := parts h
    rw [finish,ih t]
    cases u <;> cases b <;> simp [val,move,next,valid] at * <;> omega

theorem result (u : Count) : q u.p u=u.second := by cases u <;> rfl
end Count

abbrev Rule := Count → Bool → Word
def emit (f : Rule) (u : Count) : Word → Word
  | [] => []
  | b::bs => f u b ++ emit f (u.move b) bs

def initial (n : Nat) (u : Count) (b : Bool) := Depth.writes n u.p b
def action (n : Nat) (p : Bool) (u : Count) (b : Bool) : Word :=
  if b then match u with
    | .zero | .four => if p then letters (n*4) else Choice.zeros (n*2)
    | .one | .three => Choice.zeros (n/2)
    | .two => if p then Choice.zeros (n*2) else Lanes.ones (n*2)
  else match u with
    | .one => if p then [] else [false]
    | .three => if p then [false] else []
    | _ => []

variable {f g : Rule} {p b : Bool} {u : Count} {n : Nat} {bs : Word}

theorem visit (h : u.fits bs) (p : Bool) (q : Count → Bool)
    (e : ∀ u b,u.valid b → machine.walk p (q u) (f u b)=(q (u.move b),g u b)) :
    machine.walk p (q u) (emit f u bs)=(q (u.finish bs),emit g u bs) := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨a,t⟩ := Count.parts h
    rw [emit,Weave.Machine.append,e _ _ a]
    dsimp only
    rw [ih t,Count.finish,emit]

theorem scan (n : Nat) (u : Count) (bs : Word) :
    Depth.scan n u.p bs=((u.finish bs).p,emit (initial n) u bs) := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    rw [Depth.scan,←Count.phase,ih,Count.finish,emit];rfl

theorem raiseOnes (n : Nat) :
    machine.walk false true (letters n)=(true,Lanes.ones n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,Weave.Machine.append,
      show machine.walk false true pair=(true,[true]) from rfl]
    dsimp only
    rw [ih];rfl

theorem letter (l : n%2=0) (p : Bool) (u : Count) (b : Bool) (v : u.valid b) :
    machine.walk p (Count.q p u) (initial n u b)=
      (Count.q p (u.move b),action n p u b) := by
  have even (p a : Bool) : machine.walk p a (Choice.zeros n)=(a,Choice.zeros (n/2)) := by
    have w := Second.zeroWalk (n/2) p a
    rw [show n/2*2=n by omega] at w
    exact w
  cases u <;> cases b <;> cases p <;>
    simp [Count.valid,Count.p,Count.odd,Count.q,Count.move,Count.next,initial,
      Depth.writes,action] at v ⊢ <;>
    first | rfl | exact Lanes.plain _ | exact even _ _ | exact Choice.lower _ |
      exact raiseOnes _ | (rw [active,show n*2*2=n*4 by omega]) | contradiction

theorem next (n : Nat) (h : Count.fits .zero bs) (l : n%2=0) :
    machine.turn (Depth.scan n Count.zero.p bs)=
      ((Count.zero.finish bs).second,emit (action n (Count.zero.finish bs).p) .zero bs) := by
  rw [scan,Weave.Machine.turn]
  have g := visit h (Count.zero.finish bs).p (Count.q (Count.zero.finish bs).p)
    (letter l (Count.zero.finish bs).p)
  rw [Count.result] at g
  exact g

theorem second (d : Nat) (h : Count.fits .zero bs) :
    Code.epoch (Depth.source d bs) (2*d+6)=Weave.start table
      ((Count.zero.finish bs).second,
        emit (action (Depth.maximum d) (Count.zero.finish bs).p) .zero bs) := by
  rw [show 2*d+6=2*d+4+1+1 by omega,Code.epoch,Code.epoch,Depth.beyond,Weave.first,Weave.second]
  change Weave.start _ (Weave.turn machine.compile (Depth.scan (Depth.maximum d) Count.zero.p bs))=_
  rw [Weave.Machine.exactly,next _ h (Second.even _)]

end Rule30.TrackSpool.Five
