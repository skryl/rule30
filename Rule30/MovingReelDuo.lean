import Rule30.MovingReelBeadResidual
import Rule30.CompassGrowthCounterRaceDualTwice

/-!
Two consecutive families of actual Bobbin rewrites. A terminal
low on the right erases five highs. A high writes five new 2s,
which toggle on every later positive sweep on the left.
-/
namespace Rule30.MovingReel.Duo
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (lift tree digits decode tags tail)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select (spin)

def one (n : Nat) := Bead.nest [true] n
def digit (b : Bool) : Digit := if b then 2 else 1
def five (r : Digit) : Tape := [r,r,r,r,r]
def slot (b : Bool) := Bead.slot (!b)
def supply (b : Bool) := slot b++(slot b++(slot b++(slot b++slot b)))
def records (m j : Nat) (b : Bool) :=
  tags (one (m+2+j))++(tags (one j)++(supply b++(tags (tree j)++tail)))
def input (m j : Nat) (b : Bool) := load (records m j b)
def pair (i j : Nat) (b : Bool) := State.mk 0
  (digits (one i)++(digits (one j)++(five (digit b)++digits (tree j))))
def pending (m : Nat) (b : Bool) :=
  State.mk 0 (digits (one m)++five (digit b))
def spare (m : Nat) := State.mk 0 (digits (one m))
def queue (m j : Nat) (b : Bool) (n : Nat) :=
  read (input m j b) (stamp (input m j b) (2+n))

theorem loadSlots (b : Bool) : count 1 (supply b)=⟨1,five (digit b)⟩ := by
  cases b <;> rfl

theorem install (m j : Nat) (b : Bool) :
    turns (scan 0 (input m j b)) 2=pair (m+2+j) j b := by
  rw [input,transduction,records,Bead.transport,Bead.transport,count.append,
    loadSlots,Bead.transport]
  change pre _ (pre _ (pre _ (pre _ ⟨0,[]⟩)))=_
  simp only [pre,List.append_nil,pair]

theorem toggle (b : Bool) :
    send 0 (five (digit b))=⟨0,five (digit (!b))⟩ := by cases b <;> rfl

theorem advance (i j : Nat) (b : Bool) :
    turn (pair (i+1) (j+1) b)=pair i j (!b) := by
  change send 0 (digits (lift (one i))++(digits (lift (one j))++
    (five (digit b)++digits (lift (tree j)))))=_
  rw [send.append,(decode _).1,send.append,(decode _).1,
    send.append,toggle,(decode _).1]
  rfl

theorem iter (i j n : Nat) (b : Bool) :
    turns (pair (i+n) (j+n) b) n=pair i j (spin b n) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [turns,show i+(n+1)=i+1+n by omega,show j+(n+1)=j+1+n by omega,
      ih,advance,spin]

theorem before (m : Nat) {j n : Nat} (a : n≤j) (b : Bool) :
    queue m j b n=pair (m+2+(j-n)) (j-n) (spin b n) := by
  have p := iter (m+2+(j-n)) (j-n) n b
  rw [Nat.add_assoc,Nat.sub_add_cancel a] at p
  rw [queue,ForwardLoom.Bobbin.Fifo.exact,turns.add,install,p]

def result (m : Nat) (b : Bool) :=
  State.mk 0 (digits (one (m+1))++five (if b then 2 else 3))

theorem terminal (m : Nat) (b : Bool) : turn (pair (m+2) 0 b)=result m b := by
  change send 0 (digits (lift (one (m+1)))++(digits (one 0)++
    (five (digit b)++digits (tree 0))))=_
  rw [send.append,(decode _).1]
  cases b <;> rfl

theorem nextQueue (m j n : Nat) (b : Bool) :
    queue m j b (n+1)=turn (queue m j b n) := by
  rw [queue,queue,ForwardLoom.Bobbin.Fifo.exact,ForwardLoom.Bobbin.Fifo.exact,
    ←Nat.add_assoc,turns]

theorem decision (m j : Nat) (b : Bool) :
    queue m j b (j+1)=result m (spin b j) := by
  rw [nextQueue,before m (Nat.le_refl _),Nat.sub_self,Nat.add_zero,terminal]

theorem quietTurn (m : Nat) (b : Bool) :
    turn (pending (m+1) b)=pending m (!b) := by
  change send 0 (digits (lift (one m))++five (digit b))=_
  rw [send.append,(decode _).1,toggle]
  rfl

theorem later {j : Nat} {b : Bool} (v : spin b j=true) {m n : Nat} (l : n≤m) :
    queue m j b (j+2+n)=pending (m-n) (spin false n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,nextQueue,decision,v]
    exact quietTurn m true
  | succ n ih =>
    rw [Nat.add_succ,nextQueue,ih (by omega),spin]
    have h := quietTurn (m-(n+1)) (spin false n)
    rw [show m-(n+1)+1=m-n by omega] at h
    exact h

end Rule30.MovingReel.Duo
