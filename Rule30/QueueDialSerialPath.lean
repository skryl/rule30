import Rule30.QueueDialSerialRelay

/-! A sequence of optional one-cell interventions on a single copy. All-false choices recover the exact autonomous orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 40000

open Weft (index rank tape layout row start visit place anchor launch due)
open Weft (gap enough contact cell value altered column meeting)
open Surge (cross)
open Flare.Cut (PulseAt)
open Flare.Mill (slide slideRun slideWord)


def date (u : Pairs) (i : Nat) := Weft.launch u+156*i
def base (u : Pairs) (i : Nat) := Weft.anchor u-78*↑i
def whenAt (u : Pairs) (i : Nat) := date u i+134
def whereAt (u : Pairs) (i : Nat) := base u i-66

def branch (x : Nat → Row) (s : Nat) (z : Int) (b : Bool) (t : Nat) :=
  if t<s then x t else run (change (x s) z b) (t-s)
def path (u : Pairs) (f : Nat → Bool) : Nat → Nat → Row
  | 0 => run (row u)
  | i+1 => branch (path u f i) (whenAt u i) (whereAt u i) (f i)
def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => parity f i ^^ f i
def answer (u : Pairs) (f : Nat → Bool) (i : Nat) := sameBits u ^^ parity f i
def state (u : Pairs) (f : Nat → Bool) (i : Nat) := path u f i (date u i)

variable (u : Pairs) (f : Nat → Bool) (i : Nat)

theorem ordinary : path u (fun _ => false) i=run (row u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [path,ih]
    funext t
    rw [branch]
    split
    · rfl
    rw [change,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega)]

theorem future (k : Nat) : path u f i (date u i+k)=run (state u f i) k := by
  cases i
  · rw [state,path,run_add]
  rename_i i
  rw [state,path,branch,if_neg (by unfold whenAt date;omega),branch,
    if_neg (by unfold whenAt date;omega),←run_add]
  rw [show date u (i+1)+k-whenAt u i=date u (i+1)-whenAt u i+k by unfold whenAt date;omega]

theorem before (t : Nat) (l : t<whenAt u i) : path u f (i+1) t=path u f i t := by
  rw [path,branch,if_pos l]

theorem after (d : Nat) :
    path u f (i+1) (whenAt u i+d)=run (cut (state u f i) (base u i) (f i)) d := by
  rw [path,branch,if_neg (by omega),Nat.add_sub_cancel_left,whenAt,future];rfl

theorem next : state u f (i+1)=run (cut (state u f i) (base u i) (f i)) 22 := by
  rw [state,show date u (i+1)=whenAt u i+22 by unfold whenAt date;omega,after]

theorem initial : Carry (run (row u) (Weft.launch u)) (Weft.anchor u) (sameBits u) := by
  cases h : sameBits u
  · rw [Carry,if_neg (by decide)]
    intro t z g
    rw [←run_add,Weft.blocked u h _ _ g]
    have := Weft.base u
    exact Flare.same (by omega)
  exact ((Weft.route u).2.1 h).2.2

theorem stored : Carry (state u f i) (base u i) (answer u f i) := by
  induction i with
  | zero =>
    simp only [state,path,date,Nat.mul_zero,Nat.add_zero,base,Int.natCast_zero,
      Int.mul_zero,Int.sub_zero,answer,parity,Bool.xor_false]
    exact initial u
  | succ i ih =>
    rw [next,show base u (i+1)=base u i-78 by unfold base;omega,
        show answer u f (i+1)=(answer u f i ^^ f i) by rw [answer,parity,answer,Bool.xor_assoc]]
    exact relay ih _

theorem edit :
    path u f i (whenAt u i) (whereAt u i)=answer u f i ∧
    path u f (i+1) (whenAt u i) (whereAt u i)=(answer u f i ^^ f i) := by
  constructor
  · rw [whenAt,future]
    exact high (stored u f i)
  rw [←Nat.add_zero (whenAt u i),after,run]
  exact output (stored u f i) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
