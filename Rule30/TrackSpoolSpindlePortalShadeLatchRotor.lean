import Rule30.TrackSpoolSpindlePortalShadeLatch

/-!
Eight distinguishable phases in a nine-ray moving register.
A three-ray command increments modulo eight in two ticks.
The second command independently permutes the two parity classes.
Both rebuild every raw cell, so the words compose without a reset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
namespace Rotor

abbrev Index := Fin 8

def word (q : Index) : Nat :=
  match q.val with
  | 0 => 93
  | 1 => 461
  | 2 => 115
  | 3 => 476
  | 4 => 95
  | 5 => 460
  | 6 => 113
  | _ => 477

def join (q : Index) (s : Tape) := Rec.concat (word q).testBit 9 s

def permute (q : Index) : Index :=
  match q.val with
  | 0 => 2
  | 1 => 5
  | 2 => 0
  | 3 => 7
  | 4 => 6
  | 5 => 3
  | 6 => 4
  | _ => 1

inductive Op where
  | advance
  | perm
  deriving DecidableEq

def Op.apply : Op → Index → Index
  | .advance,q => q+1
  | .perm,q => permute q

def Op.bits : Op → Nat
  | .advance => 4
  | .perm => 0xfd2cf9043493594

def Op.width : Op → Nat
  | .advance => 3
  | .perm => 60

def Op.history : Op → Trace
  | .advance => digits "22"
  | .perm => digits "20002122012201220212012121202012212020122"

def Op.ticks (c : Op) := c.history.length
def Op.load (c : Op) (s : Tape) := plate c.bits c.width c.history s
def Op.key (c : Op) (q : Index) := word q+512*c.bits

theorem Op.time (c : Op) : c.ticks=(if c=.advance then 2 else 41) := by
  cases c <;> rfl

theorem Op.check (c : Op) (q : Index) :
    free (c.width+7) (Range.pack (c.key q) (c.width+7)) c.history=true ∧
    read (band (Range.pack (c.key q) (c.width+7)) c.ticks) c.width 9
      (word (c.apply q))=true := by
  cases c <;> revert q <;> decide +kernel

theorem Op.formed (c : Op) (q : Index) (s : Tape) (j : Nat) (l : j<c.width+9) :
    join q (c.load s) j=(c.key q).testBit j := by
  have p (c : Op) : ∀(q : Index) (j : Fin (c.width+9)),
      (if j.val<9 then (word q).testBit j.val else c.bits.testBit (j.val-9))=
      (c.key q).testBit j.val := by
    cases c <;> decide +kernel
  rw [join,Rec.concat,←show (if j<9 then (word q).testBit j else c.bits.testBit (j-9))=
    (c.key q).testBit j from p c q ⟨j,l⟩]
  split
  · rfl
  rw [load,plate,Rec.concat,if_pos (by omega)]

variable {q : Index}

theorem together (h : Window x n 9 (word q).testBit) (d : drop x (n+9)=s) :
    drop x n=join q s := by
  funext j
  rw [join,Rec.concat]
  split
  · exact h j (by assumption)
  have f := congrFun d (j-9)
  rw [drop,show n+9+(j-9)=n+j by omega] at f
  exact f

theorem Op.go {c : Op} (l : 2≤n) (d : drop x n=join q (c.load s)) :
    drop (steps x c.ticks) (n+c.width)=join (c.apply q) s := by
  have w : Window x n (c.width+7+2) (c.key q).testBit :=
    fun j e=>(congrFun d j).trans (c.formed q s j e)
  have g := c.check q
  apply together
  · exact see (v:=[]) (t:=c.ticks) l w rfl (by rw [survey];exact g.2) (by omega)
  have p : Future x (n+c.width+9) c.history := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm 2 n] at w ⊢
    exact free_ok (Range.inside w) g.1
  have t : trace (steps x c.ticks) (n+c.width+9) c.ticks=c.history.reverse := p
  rw [Repeat.before,t,show n+c.width+9=n+9+c.width by omega,Rec.split x,
    Rec.split x,d,join,Rec.tail,load,plate,Rec.tail,Repeat.packed]

end Rotor
end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
