import Rule30.TrackSpoolSpindlePortalShadeLatchPort

/-!
A state is held as x 0 1 1 y on five consecutive rays. Each
command transports that pair, reinstalls its three separating
cells, and leaves an independent continuation. The turn uses the
eastern bit to change the western output, and the western bit to
change the eastern output.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
variable {q : State}

inductive Op where
  | turn
  | toggle
  | merge
  | idle
  | parity
  | negate
  | borrow
  | imply
  | cycle
  | both
  deriving DecidableEq

def Op.apply : Op → State → State
  | .turn,q => ⟨!q.hi,q.lo⟩
  | .toggle,q => ⟨q.lo == q.hi,q.hi⟩
  | .merge,q => ⟨q.lo || !q.hi,q.hi⟩
  | .idle,q => q
  | .parity,q => ⟨q.lo ^^ q.hi,q.hi⟩
  | .negate,q => ⟨q.lo,!q.hi⟩
  | .borrow,q => ⟨q.lo ^^ q.hi,q.hi && !q.lo⟩
  | .imply,q => ⟨q.hi,!q.lo || q.hi⟩
  | .cycle,q => ⟨q.lo == q.hi,!q.hi⟩
  | .both,q => ⟨q.lo && q.hi,q.lo && q.hi⟩

def Op.bits : Op → Nat
  | .turn => 0x187f200cf
  | .toggle => 0x2e
  | .merge => 0x36
  | .idle => 0x17c
  | .parity => 0x396
  | .negate => 0x37c
  | .borrow => 0x9a0cf
  | .imply => 0x60272
  | .cycle => 0xe
  | .both => 0x52f4e

def Op.history : Op → Trace
  | .turn => digits "121222021202021201212120"
  | .toggle => digits "2120"
  | .merge => digits "002020"
  | .idle => digits "1212120"
  | .parity => digits "02122012"
  | .negate => digits "2020212"
  | .borrow => digits "22021212220212"
  | .imply => digits "12121212020212"
  | .cycle => digits "0212"
  | .both => digits "12121220200212"

def Op.width : Op → Nat
  | .turn => 34
  | .toggle => 6
  | .merge | .idle | .negate => 10
  | .parity => 12
  | .borrow | .imply | .both => 20
  | .cycle => 6

def Op.ticks (c : Op) := c.history.length
def Op.key (c : Op) (q : State) := q.word+32*c.bits
def Op.load (c : Op) (s : Tape) := plate c.bits c.width c.history s

theorem Op.check (c : Op) (q : State) :
    free (c.width+3) (Range.pack (c.key q) (c.width+3)) c.history=true ∧
    read (band (Range.pack (c.key q) (c.width+3)) c.ticks) c.width 5
      (c.apply q).word=true := by
  rcases q with ⟨a,b⟩
  cases c <;> cases a <;> cases b <;> decide +kernel

theorem Op.formed (c : Op) (q : State) (s : Tape) (j : Nat) (l : j<c.width+5) :
    join q (c.load s) j=(c.key q).testBit j := by
  have p (c : Op) (q : State) (j : Fin (c.width+5)) :
      (if j.val<5 then q.word.testBit j.val else c.bits.testBit (j.val-5))=
      (c.key q).testBit j.val := by
    rcases q with ⟨a,b⟩
    cases c <;> cases a <;> cases b <;> decide +revert +kernel
  rw [join,Rec.concat,←show (if j<5 then q.word.testBit j else c.bits.testBit (j-5))=
    (c.key q).testBit j from p c q ⟨j,l⟩]
  split
  · rfl
  rw [load,plate,Rec.concat,if_pos (by omega)]

theorem Op.go {c : Op} (l : 2≤n) (d : drop x n=join q (c.load s)) :
    drop (steps x c.ticks) (n+c.width)=join (c.apply q) s := by
  have w : Window x n (c.width+3+2) (c.key q).testBit :=
    fun j e=>(congrFun d j).trans (c.formed q s j e)
  have g := c.check q
  apply together
  · exact see (v:=[]) (t:=c.ticks) l w rfl (by rw [survey];exact g.2) (by omega)
  have p : Future x (n+c.width+5) c.history := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm 2 n] at w ⊢
    exact free_ok (Range.inside w) g.1
  have t : trace (steps x c.ticks) (n+c.width+5) c.ticks=c.history.reverse := p
  rw [Repeat.before,t,show n+c.width+5=n+5+c.width by omega,Rec.split x,
    Rec.split x,d,join,Rec.tail,load,plate,Rec.tail,Repeat.packed]

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
