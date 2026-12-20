import Rule30.TrackSpoolCrossSource

/-! Two consecutive carries after the independent lanes. At most
two cold symbols may be placed anywhere among arbitrarily many
live ones. A second bit distinguishes the initial run of ones from
the suffix after two singleton crossings, even though the first
parity has returned to its initial value. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

inductive Count where
  | none | one | two
  deriving Repr, DecidableEq

namespace Count
def val : Count → Nat | none => 0 | one => 1 | two => 2
def p : Count → Bool | none | two => true | one => false
def q : Count → Bool | none | one => true | two => false
def clear : Count → Bool | none => true | one | two => false
def step (u : Count) (b : Bool) : Count :=
  if b then u else match u with | none => one | one | two => two
def valid (u : Count) (b : Bool) := u≠two ∨ b=true
def fits (u : Count) (bs : Word) := u.val+bs.count false≤2
def finish (u : Count) : Word → Count
  | [] => u
  | b::bs => finish (u.step b) bs

variable {u : Count} {b : Bool} {bs : Word}

theorem parts (h : u.fits (b::bs)) : u.valid b ∧ (u.step b).fits bs := by
  cases u <;> cases b <;> simp [fits,val,valid,step] at * <;> omega

theorem toggle (h : u.valid b) : (u.step b).p=if b then u.p else !u.p := by
  cases u <;> cases b <;> first | rfl | simp [valid] at h

theorem amount (h : u.fits bs) : (u.finish bs).val=u.val+bs.count false := by
  induction bs generalizing u with
  | nil => simp [finish]
  | cons b bs ih =>
    obtain ⟨a,m⟩ := parts h
    rw [finish,ih m]
    cases u <;> cases b <;> simp [val,step,valid] at * <;> omega

theorem cursor (n : Nat) (h : u.fits bs) :
    (Depth.scan n u.p bs).1=(u.finish bs).p := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    have t := parts h
    rw [finish,←ih t.2,toggle t.1];rfl
end Count

def write (n : Nat) (p : Bool) (u : Count) (b : Bool) :=
  if b then match u with
    | .none => if p then letters (n*4) else Choice.zeros (n*2)
    | .one => Choice.zeros (n/2)
    | .two => Choice.zeros (n*2)
  else []

def flush (n : Nat) (p : Bool) (u : Count) : Word → Word
  | [] => []
  | b::bs => write n p u b ++ flush n p (u.step b) bs

variable {n : Nat} {u : Count} {p b : Bool} {bs : Word}

theorem zeroWalk (m : Nat) (p a : Bool) :
    machine.walk p a (Choice.zeros (m*2))=(a,Choice.zeros m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.succ_mul,show Choice.zeros (m*2+2)=[false,false]++Choice.zeros (m*2) from rfl,
      Weave.Machine.append,
      show machine.walk p a [false,false]=(a,[false]) by cases p <;> cases a <;> rfl]
    dsimp only
    rw [ih];rfl

theorem keep (m : Nat) : machine.walk false false (letters m)=(false,Choice.zeros m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show letters (m+1)=pair++letters m from rfl,Weave.Machine.append,
      show machine.walk false false pair=(false,[false]) from rfl]
    dsimp only
    rw [ih];rfl

theorem letter (h : u.valid b) (a : (u.step b)=.two → p=true) (l : n%2=0) :
    machine.walk p (p && u.q) (Depth.writes n u.p b)=
      (p && (u.step b).q,write n p u b) := by
  have even (p a : Bool) : machine.walk p a (Choice.zeros n)=(a,Choice.zeros (n/2)) := by
    have w := zeroWalk (n/2) p a
    rw [show n/2*2=n by omega] at w
    exact w
  cases u <;> cases b <;> cases p <;>
    simp only [Count.valid,Count.step,Count.p,Count.q,Depth.writes,write,
      Bool.false_eq_true,↓reduceIte,Bool.false_and,Bool.true_and] at * <;>
    first | rfl | exact keep _ | exact even _ _ | exact Choice.lower _ |
      (rw [active,show n*2*2=n*4 by omega]) | exfalso;simp_all

theorem visit (h : u.fits bs) (a : u.finish bs=.two → p=true) (l : n%2=0) :
    machine.walk p (p && u.q) (Depth.scan n u.p bs).2=
      (p && (u.finish bs).q,flush n p u bs) := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    have t := Count.parts h
    have k : u.step b=.two → p=true := by
      intro v
      apply a
      rw [Count.finish]
      have q := Count.amount t.2
      rw [v] at *
      cases he : Count.finish .two bs <;> rw [he] at q <;> simp [Count.val] at q ⊢ <;> omega
    rw [Depth.scan,Count.finish,flush]
    dsimp only
    rw [Weave.Machine.append,letter t.1 k l]
    dsimp only
    rw [←Count.toggle t.1,ih t.2 a]

theorem even (d : Nat) : Depth.maximum d%2=0 := by
  rw [Depth.maximum,Depth.live,←Nat.add_assoc,Nat.pow_succ];omega

theorem next (n : Nat) (h : Count.fits .none bs) (l : n%2=0) :
    machine.turn (Depth.scan n Count.none.p bs)=
      ((Count.finish .none bs).clear,flush n (Count.finish .none bs).p .none bs) := by
  rw [Weave.Machine.turn,Count.cursor _ h]
  have a := visit (p:=(Count.finish .none bs).p) h (fun h => by rw [h];rfl) l
  rw [Count.q,Bool.and_true] at a
  rw [a]
  cases Count.finish .none bs <;> rfl

theorem second (d : Nat) (h : Count.fits .none bs) :
    Code.epoch (Depth.source d bs) (2*d+6)=Weave.start table
      ((Count.finish .none bs).clear,flush (Depth.maximum d) (Count.finish .none bs).p .none bs) := by
  rw [show 2*d+6=2*d+4+1+1 by omega,Code.epoch,Code.epoch,Depth.beyond,Weave.first,Weave.second]
  change Weave.start _ (Weave.turn machine.compile (Depth.scan (Depth.maximum d) Count.none.p bs))=_
  rw [Weave.Machine.exactly,next _ h (even d)]

end Rule30.TrackSpool.Second
