import Rule30.GridRevisitMajoritySignedZeroGate
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalPath
import Rule30.BobbinRelayRailTwentyThreeParallelFieldRegister

/-!
Only two rays are needed after the last signed command. At each
12-tick slot, one cell tests the remaining count. The other remains
high, so the pulse gives an independent comparison and another clock
period to the western memory. The input to that memory starts hot.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Ripple (history)
open Twin.Stage Field.Crystal
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def wave := digits "122212122202"
def lead := digits "12221"
def clock := digits "212220212221"
def plate (s : Tape) := Crystal.plate 2 1 lead s
def active (i : Nat) (b : Bool) (j : Nat) := decide (j<i) || b
def period (s : Tape) (i : Nat) := fillTrace (Twin.train clock.reverse [] i) s

private def mark (c : Bool) := digits (if c then "12002" else "02002")

theorem steadyHead : Steady history wave.reverse 1 2 := by
  apply steady <;> decide +kernel

private theorem pulseHead (b : Bool) : Piece (mark b).reverse lead 2 1 := by
  apply piece (l:=0) <;> cases b <;> decide +kernel

variable {x s : Tape} {n i j : Nat} {b : Bool}

private theorem introTrace (h : Running x n i b) :
    ∃v, Future x n ((mark (active i b 0)).reverse ++ hot::v) := by
  cases i with
  | zero =>
    cases b with
    | false => exact ⟨digits "01222",h.mark.future⟩
    | true => exact ⟨digits "200020",h.mark.future⟩
  | succ i =>
    rw [Nat.add_comm] at h
    rw [active,decide_eq_true (show 0<i+1 by omega),Bool.true_or]
    exact ⟨digits "201220",h.pulses.split.1⟩

private theorem tip (h : Running x n i b) : Future x n (mark (active i b 0)).reverse := by
  obtain ⟨v,q⟩ := introTrace h
  rw [Future,List.length_reverse,List.reverse_reverse]
  exact (Live.split q).1

private theorem prepare (h : Running x n i b) (l : j≤i) :
    Future x n (film history j (mark (active i b j)).reverse) := by
  rw [show i=j+(i-j) by omega] at h
  have z := tip (h.delay (i:=j) (j:=i-j))
  rw [active,show decide (0<i-j)=decide (j<i) by simp;omega] at z
  rw [film]
  apply Future.join
  · rw [Future,List.length_reverse,List.reverse_reverse,train_len,show history.length=12 by rfl,List.length_nil,Nat.add_zero]
    exact h.pulses.split.1
  rw [List.length_reverse,train_len,show history.length=12 by rfl,List.length_nil,Nat.add_zero]
  exact z

private theorem align (j : Nat) :
    film wave.reverse j lead=lead ++ (Twin.train clock.reverse [] j).reverse := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j+1=1+j by omega,←film_more,film,ih,←List.append_assoc]
    rw [Nat.add_comm 1 j,append_train,List.reverse_append,←List.append_assoc]
    rfl

theorem count (hn : 2≤n) (h : Running x n i b) (d : drop x n=plate s) (l : j≤i) :
    drop (steps x (12*j+5)) (n+2)=period s j := by
  have r := Piece.lift (pulseHead (active i b j)) steadyHead rfl j hn (prepare h l) (Stage.unpack d).1
  rw [align] at r
  have a := (Stage.unpack d).2
  rw [Future,List.length_append,List.length_reverse,train_len,
    show clock.reverse.length=12 from rfl,show lead.length=5 from rfl,
    List.length_nil,Nat.add_zero,Nat.add_comm 5,List.reverse_append,List.reverse_reverse] at r
  rw [Repeat.before,r,a,fill_append,Repeat.packed]
  rfl

structure Header (x : Tape) (n : Nat) (b : Bool) : Prop where
  high : x (n+1)=true
  side : x n=(!b)
  near : x (n-1)=true

private theorem now (hn : 2≤n) (h : Running x n i b) (d : Window x n 2 (1:Nat).testBit) :
    Header (steps x 5) n (active i b 0) := by
  obtain ⟨v,q⟩ := introTrace h
  obtain ⟨a,g⟩ := Live.split q
  have len (c : Bool) : (mark c).length=5 := by cases c <;> rfl
  rw [At,len] at a
  rw [len] at g
  have u := (future_cons.mp g).1
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hn
  rw [show n=m+2 by omega,Growth.decode] at u
  have r (k : Nat) (l : k<2) : steps x 5 (n+k)=
      (Repeat.manyBits (mark (active i b 0)) 1).testBit k := by
    change drop (steps x 5) n k=_
    rw [Repeat.before,a,fillLocalMany (x:=drop x n) (y:=(1:Nat).testBit) d _ _ l,
      Repeat.many_ok]
  have a (c : Bool) : (Repeat.manyBits (mark c) 1).testBit 1=true ∧
      (Repeat.manyBits (mark c) 1).testBit 0=(!c) := by cases c <;> decide +kernel
  refine ⟨(r _ (by decide)).trans (a _).1,(r 0 (by decide)).trans (a _).2,?_⟩
  rw [show n-1=m+1 by omega]
  exact (by decide : ∀a b : Bool,Growth.triple a b=hot → b=true) _ _ u

theorem header (hn : 2≤n) (h : Running x n i b) (d : drop x n=plate s) (l : j≤i) :
    Header (steps x (12*j+5)) n (active i b j) := by
  rw [show i=j+(i-j) by omega] at h
  have z : Window (steps x (12*j)) n 2 (1:Nat).testBit := by
    intro k r
    change drop (steps x _) n k=_
    rw [Repeat.before,show trace _ _ _=Twin.train history [] j from h.pulses.split.1,
      fillLocalMany (x:=drop x n) (y:=(1:Nat).testBit) (Stage.unpack d).1 _ _ r]
    exact steadyHead.still j k r
  have a := now hn (h.delay (i:=j) (j:=i-j)) z
  rw [active,show decide (0<i-j)=decide (j<i) by simp;omega,←steps_add] at a
  exact a

end Rule30.Grid.Revisit.Majority.Signed.Zero
