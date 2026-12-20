import Rule30.BobbinLogicTailBoundaryPort

/-! A delay-free alternative for these particular packets. Each bit
contributes a signed weight determined by the stage, current source
phase, a parity bit, and the bit itself. The running balance first
reaches zero on the very last low of the generation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000

def capacity (i : PC) : Nat := [3,5,3,2,3,2,3,2,3][i.val]!

/-- Weights are stored one above their signed values. Columns are
0-low, 0-high, 1-low, 1-high, and so on through 4-high. -/
def table (i : PC) : List Nat :=
  [[1,1,1,2,1,2,0,2,1,1],
   [],
   [0,1,1,2,1,1,1,1,1,2],
   [0,2,1,2,1,2,1,2,1,1],
   [1,1,1,2,1,1,1,2,0,2],
   [1,1,1,2,1,1,1,2,0,2],
   [0,2,1,2,1,1,1,2,1,0],
   [0,2,1,2,1,2,1,2,1,1],
   [1,1,0,2,1,2,1,2,1,1]][i.val]!

def weight (i : PC) (p : Digit) (odd b : Bool) :=
  if i=1 then if b then 3 else if odd then 0 else 1
  else (table i)[2*p.val+b.toNat]!

structure Token where
  pos : Digit
  odd : Bool
  count : Nat
deriving DecidableEq, Repr

def full (i : PC) (p : Digit) : Token := ⟨p,false,capacity i⟩
def empty (p : Digit) : Token := ⟨p,false,0⟩

def move (i : PC) (s : Token) (b : Bool) : Token :=
  ⟨s.pos+1,if i=1 then !s.odd else s.odd,s.count+weight i s.pos s.odd b-1⟩

def limit (i : PC) : Nat := [4,7,4,3,5,4,5,3,3][i.val]!

def within (i : PC) (s : Token) (b : Bool) : Bool :=
  0<s.count && s.count≤limit i && (move i s b).count≤limit i

/-- Premature zero or exceeding the stage-specific register would fail. -/
def feed (i : PC) (s : Token) : Word → Option Token
  | [] => some s
  | b::w => if within i s b then feed i (move i s b) w else none

theorem feed.append {i : PC} {s r : Token} {u : Word} (v : Word)
    (h : feed i s u=some r) : feed i s (u++v)=feed i r v := by
  induction u generalizing s with
  | nil => rw [feed,Option.some.injEq] at h;rw [h];rfl
  | cons a u ih =>
    rw [feed] at h
    rw [List.cons_append,feed]
    split at h
    · rename_i t
      rw [if_pos t]
      exact ih h
    · contradiction

theorem feed.many {i : PC} {s : Token} {w : Word} (h : feed i s w=some s) (n : Nat) :
    feed i s (copies w n)=some s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,feed.append _ h];exact ih

theorem packet (i : PC) :
    feed (i+1) (full (i+1) (port i.val)) (body i.val)=some (full (i+1) (port i.val)) ∧
    feed (i+1) (full (i+1) (port i.val)) (lows (delta i))=some (empty (port (i.val+1))) := by
  decide +revert +kernel

theorem meter (p : Digit) :
    feed 1 (full 1 p) (children unit)=some (full 1 (p+1)) ∧
    feed 1 (full 1 p) (lows 0)=some (empty p) := by
  decide +revert +kernel

theorem units (p : Digit) (n : Nat) :
    feed 1 (full 1 p) (children (rep unit n))=some (full 1 (p+phase n)) := by
  rw [batches]
  induction n generalizing p with
  | zero => simp [copies,feed,phase]
  | succ n ih =>
    rw [copies,feed.append _ (meter p).1,ih,phase.add]
    exact congrArg (fun q => some (full 1 q))
      ((show ∀a b : Digit,a+1+b=a+(b+1) by decide) p _)

def Aligned (x : Machine) :=
  feed x.1.pc (full x.1.pc x.1.pos) x.2=some (empty (scan x.1.pos x.2).write)

theorem children_ok (i : PC) (n : Nat) :
    Aligned (answer i ⟨port i.val,rep (row i.val) n⟩) := by
  unfold Aligned
  rw [view]
  have e := repeated (step i).1 n
  simp only [turn,e,(step i).2.1]
  dsimp only [answer]
  rw [batches,←show body i.val=children (row i.val) from rfl,feed.append _ (feed.many (packet i).1 n)]
  exact (packet i).2

theorem variable_ok (n : Nat) : Aligned (answer 0 ⟨4,rep unit n⟩) := by
  unfold Aligned
  rw [view]
  simp only [turn,pressure,show delta 0=0 by rfl,Fin.add_zero]
  change feed 1 (full 1 4) (children (rep unit n)++lows 0)=_
  rw [feed.append _ (units 4 n)]
  exact (meter _).2

/-- Rotate two trailing lows of the steady-state packet to the front
to align the seed with source phase zero. -/
def seedWord : Word := [false,false]++(body 8).take 33
def load (n : Nat) : Machine := (⟨0,10,0⟩,copies seedWord n++lows 4)

theorem loaded (n : Nat) (hn : 0<n) : Ready (load n) n ∧ Aligned (load n) := by
  have plane : scan 0 (copies seedWord n)=⟨0,rep unit n⟩ := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copies,scan.append,show scan 0 seedWord=⟨0,unit⟩ by decide +kernel]
      change pre unit (scan 0 (copies seedWord n))=_
      rw [ih];rfl
  have init : scan 0 (load n).2=⟨4,rep unit n⟩ := by
    rw [load,scan.append,plane,close,pre,List.append_nil]
    rfl
  constructor
  · exact ⟨rfl,rfl,init,⟨copies seedWord n,4,
      (checked (w:=seedWord) (by decide +kernel)).repeat hn,rfl⟩⟩
  · unfold Aligned
    change feed 0 (full 0 0) (load n).2=some (empty (scan 0 (load n).2).write)
    rw [init,load]
    have v : feed 0 (full 0 0) seedWord=some (full 0 0) := by decide +kernel
    rw [feed.append _ (feed.many v n)]
    rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
