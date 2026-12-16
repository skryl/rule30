import Rule30.DoubleRelayBobbinTrackRetryBoot

/-! Updating both logical addresses from the two retained cells.
The signal count in the installed header supplies the length of a
selected rule as well as the time contribution of that rule. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def width (m : Nat) := if m=0 then 0 else m.log2+1

private theorem leading (w : Word) (h : w≠[]) : 2^(3*w.length-1)≤Queue.body w := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    rw [Queue.body,List.length_cons]
    by_cases e : w=[]
    · subst w
      cases b <;> decide
    have l := List.length_pos_iff.mpr e
    rw [show 3*(w.length+1)-1=3+(3*w.length-1) by omega,Nat.pow_add,show (2:Nat)^3=8 by rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (ih e)) (Nat.le_add_left ..)

theorem triples (w : Word) : width (Queue.body w)=3*w.length := by
  by_cases h : w=[]
  · subst w;rfl
  have l := leading w h
  have e := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l)
  have b := (Nat.log2_lt e).mpr (Queue.bounded w)
  have a := (Nat.le_log2 e).mpr l
  rw [width,if_neg e];omega

structure Cursor where
  nominal : Nat
  edge : Nat
deriving DecidableEq, Repr

def payload (table : Nat → Nat) (j : Nat) (b : Option Bool) :=
  if b=some true then 2*table j else 0

def move (q : Queue.Panel) (table : Nat → Nat) (j : Nat) (c : Cursor) (b : Option Bool) : Cursor :=
  let m := payload table j b
  let e := if b.isNone then c.edge+3 else c.edge
  ⟨c.nominal+q.P*(stride j b+2^e*m),e+width m⟩

def register (p : CTS.Program) (j : Nat) := Queue.signals (p.rules (Queue.phase p j))

theorem selected (p : CTS.Program) (j : Nat) (w : Word) :
    payload (register p) j w.head?=Queue.body (patch p j w) := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b
    · rfl
    · exact Queue.twice _

theorem tail_edge (j : Nat) (w : Word) :
    (if w.head?.isNone then Queue.limit j w+3 else Queue.limit j w)=
      Queue.limit (j+3) w.tail := by
  cases w with
  | nil => simp [Queue.limit]
  | cons b w => exact Queue.consLimit j b w

theorem moved (p : CTS.Program) (j t : Nat) (w : Word) :
    move (Queue.panel p) (register p) j ⟨t,Queue.limit j w⟩ w.head?=
      ⟨t+(Queue.panel p).P*duration p j w,Queue.limit (j+3) (nextTape p j w)⟩ := by
  simp only [move,selected,tail_edge,triples,stride_eq,duration]
  rw [nextTape,Queue.limit,Queue.limit,List.length_append,Nat.mul_add 3,
    Nat.add_assoc (j+3)]

theorem nondecreasing (q : Queue.Panel) (table : Nat → Nat) (j : Nat)
    (c : Cursor) (b : Option Bool) : c.nominal≤(move q table j c b).nominal :=
  Nat.le_add_right ..

end Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
