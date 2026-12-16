import Rule30.QueueVetoRaceClock

/-! A thirteen-state detector fed by one bit every ordinary tick.
Ten consecutive samples 0001000100 arm its next and final test.
Low accepts, high rejects. Both decisions absorb every future input. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Monitor

inductive State where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10
  | done (b : Bool)
  deriving DecidableEq, Repr

open State

def next : State → Bool → State
  | q0,b => if b then q0 else q1
  | q1,b => if b then q0 else q2
  | q2,b => if b then q0 else q3
  | q3,b => if b then q4 else q3
  | q4,b => if b then q0 else q5
  | q5,b => if b then q0 else q6
  | q6,b => if b then q0 else q7
  | q7,b => if b then q8 else q3
  | q8,b => if b then q0 else q9
  | q9,b => if b then q0 else q10
  | q10,b => done (!b)
  | done d,_ => done d

def read (f : Nat → Bool) : Nat → State
  | 0 => q0
  | n+1 => next (read f n) (f n)

def accepts (f : Nat → Bool) := ∃t,read f t=done true
def Decides (f : Nat → Bool) (t : Nat) (b : Bool) :=
  read f t=q10 ∧ read f (t+1)=done b

/-- Ten-bit history, oldest first, padded on the left with ones. -/
def history (f : Nat → Bool) : Nat → Nat
  | 0 => 1023
  | n+1 => (2*history f n+(f n).toNat)%1024

def tag (h : Nat) :=
  if h%1024=68 then q10 else
  if h%512=34 then q9 else
  if h%256=17 then q8 else
  if h%128=8 then q7 else
  if h%64=4 then q6 else
  if h%32=2 then q5 else
  if h%16=1 then q4 else
  if h%8=0 then q3 else
  if h%4=0 then q2 else
  if h%2=0 then q1 else q0

theorem table : ∀ v : Fin 1024,∀b : Bool,
    next (tag v.val) b=(if v.val=68 then done (!b) else tag ((2*v.val+b.toNat)%1024)) :=
  by decide +kernel

theorem signal {v : Nat} (l : v<1024) : tag v=q10 ↔ v=68 :=
  (by decide +kernel : ∀j : Fin 1024,tag j.val=q10 ↔ j.val=68) ⟨v,l⟩

variable {f : Nat → Bool} {t u : Nat} {b : Bool}

theorem short (f : Nat → Bool) (t : Nat) : history f t<1024 := by
  cases t with
  | zero => change 1023<1024;decide
  | succ n => rw [history];omega

theorem forever (g : read f t=done b) (l : t≤u) : read f u=done b := by
  induction u with
  | zero => rwa [show t=0 by omega] at g
  | succ u ih =>
    by_cases h : t=u+1
    · rwa [←h]
    rw [read,ih (by omega),next]

theorem current (h : ∀d,read f t≠done d) :
    read f t=tag (history f t) ∧ ∀j<t,history f j≠68 := by
  induction t with
  | zero => exact ⟨by rw [read,history];decide,by omega⟩
  | succ t ih =>
    obtain ⟨p,q⟩ := ih (fun d e => h d (forever e (by omega)))
    have w := table ⟨_,short f t⟩ (f t)
    dsimp only at w
    have v : history f t≠68 := by
      intro e
      apply h (!(f t))
      rw [read,p,w,if_pos e]
    refine ⟨?_,?_⟩
    · rw [history,read,p,w,if_neg v]
    intro j l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
    · exact v
    exact q j g

theorem Decides.first (g : Decides f t b) :
    history f t=68 ∧ f t=(!b) ∧ ∀j<t,history f j≠68 := by
  obtain ⟨p,q⟩ := g
  obtain ⟨e,h⟩ := current (f:=f) (t:=t) (by intro d;rw [p];simp)
  rw [read,p,next] at q
  refine ⟨(signal (short f t)).mp (e.symm.trans p),?_,h⟩
  cases b <;> cases s : f t <;> simp_all

theorem Decides.exact (g : Decides f t b) : accepts f ↔ b=true := by
  constructor
  · rintro ⟨u,e⟩
    have d := forever g.2 (u:=t+1+u) (by omega)
    rw [forever e (by omega : u≤t+1+u)] at d
    exact (State.done.inj d).symm
  intro e
  exact ⟨t+1,e ▸ g.2⟩

end Monitor

end Rule30.QueueVeto.Race
