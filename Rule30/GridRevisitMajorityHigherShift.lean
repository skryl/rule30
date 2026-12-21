import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRead
import Rule30.GridRevisitMajorityHigherLever

/-!
Pair the 48-tick pulses and move the handoff by one tick. At each
96-tick boundary the leading bit is high. Its eastern neighbor is
low exactly when another whole period is coming. The two rays are
in front of an independent register with a hot first clock trit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Shift
open Field.Crystal

def word : Nat := 0x33f3
def wave := digits "121200121220000122002121222212122201220121212122020021212121212020212220212122021212121212222212"
def pilot := wave ++ wave.take 9
def source : Dial.Source :=
  ⟨(wave.drop 9 ++ wave.take 9).reverse,
    by exact ⟨(wave.drop 9 ++ wave.take 9).reverse.take 95,rfl⟩⟩

def load (s : Tape) := Crystal.plate 15 word pilot s
def time (j : Nat) := 96*j+105

structure Panel (x : Tape) (n i : Nat) : Prop where
  floor : 2≤n
  active : Future x n (film Digit.Gate.pair i (front true))
  head : Window x n 15 word.testBit

structure Ready (x : Tape) (n i : Nat) (s : Tape) : Prop where
  floor : 2≤n
  active : live x n (2*i) true
  stored : drop x n=load s

variable {x s : Tape} {n i j : Nat}

theorem Ready.panel (h : Ready x n i s) : Panel x n i := by
  have e := h.active
  rw [Crystal.live,film,Digit.Gate.lanes] at e
  refine ⟨h.floor,e,?_⟩
  intro k l
  change drop x n k=_
  rw [h.stored,load,Crystal.plate,Rec.concat,if_pos l]

theorem order : Steady Digit.Gate.pair wave.reverse word 15 := by
  apply steady <;> decide +kernel

theorem pulse : Piece (front true) pilot 15 word := by
  apply piece (l:=13) <;> decide +kernel

theorem align (i : Nat) :
    film wave.reverse i pilot=pilot ++ (Dial.route source i).reverse := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show i+1=1+i by omega,←film_more,film,ih,←List.append_assoc]
    change wave ++ pilot ++ (Dial.route source i).reverse=
      pilot ++ (Twin.train source.word [] (1+i)).reverse
    rw [Nat.add_comm 1 i,append_train,List.reverse_append,←List.append_assoc]
    rfl

theorem Ready.clock (h : Ready x n i s) :
    Dial.Feeds source (steps x 105) (n+15) i ∧ drop (steps x 105) (n+15)=s := by
  have e : Piece (film Digit.Gate.pair i (front true)) (film wave.reverse i pilot) 15 word :=
    Crystal.Piece.lift pulse order rfl i
  rw [align] at e
  obtain ⟨g,d⟩ := Crystal.Piece.clock e h.floor h.panel.active h.stored
  rw [Future,List.length_reverse,Dial.size,List.reverse_reverse] at g
  exact ⟨g,d⟩

theorem Ready.transfer (h : Ready x n i s) (l : j≤i) :
    drop (steps x (time j)) (n+15)=Dial.applyAt source j s := by
  rw [time,Nat.add_comm,steps_add]
  exact Dial.arrive h.clock.1 l h.clock.2

theorem Panel.advance (h : Panel x n i) (l : j≤i) :
    Panel (steps x (96*j)) n (i-j) := by
  have q := h.active
  rw [show i=j+(i-j) by omega,←film_more] at q
  obtain ⟨a,b⟩ := Live.split q
  rw [At,train_len,show Digit.Gate.pair.length=96 from rfl,List.length_nil,Nat.add_zero] at a
  rw [train_len,show Digit.Gate.pair.length=96 from rfl,List.length_nil,Nat.add_zero] at b
  refine ⟨h.floor,b,?_⟩
  intro k r
  change drop (steps x _) n k=_
  rw [Repeat.before,a,fillLocalMany (x:=drop x n) (y:=word.testBit) h.head _ k r]
  exact order.still j k r

private def headTrace (p : Bool) := Lever.pilot ++ [if p then hot else cold]
private def secondTrit (p : Bool) := if p then warm else hot

private theorem inlet (h : Panel x n i) :
    ∃ u,Future x (n+13) (headTrace (decide (0<i)) ++ secondTrit (decide (0<i))::u) := by
  have w : Window x n 13 Lever.word.testBit := by
    intro k l
    rw [h.head k (by omega)]
    have m : word % 2^13=Lever.word := rfl
    rw [←m,Nat.testBit_mod_two_pow]
    simp [l]
  cases i with
  | zero =>
    have z : Piece (front true) (Lever.pilot ++ [cold,hot]) 13 Lever.word := by
      apply piece (l:=11) <;> decide +kernel
    exact ⟨[],z h.floor h.active w⟩
  | succ i =>
    have e : live x n (2*(i+1)) true := by
      rw [Crystal.live,film,Digit.Gate.lanes];exact h.active
    have p := Crystal.Piece.lift (Lever.move true) Lever.order rfl _ h.floor e w
    rw [Lever.align,Dial.route,show 2*(i+1)=2*i+1+1 by omega,
      append_train,List.reverse_append] at p
    rw [decide_eq_true (show 0<i+1 by omega)]
    refine ⟨Lever.source.word.reverse.drop 2 ++
      (Twin.train Lever.source.word [] (2*i+1)).reverse,?_⟩
    exact p

structure Sample (y : Tape) (n : Nat) (p : Bool) : Prop where
  lead : y (n+14)=true
  side : y (n+13)=(!p)
  near : y (n+12)=(!p)
  pair : (y (n+12) || y (n+11))=true

private theorem now (h : Panel x n i) : Sample (steps x 105) n (decide (0<i)) := by
  let p := decide (0<i)
  obtain ⟨u,e⟩ := inlet h
  rw [←List.reverse_reverse (headTrace p)] at e
  obtain ⟨a,b⟩ := Live.split e
  have l : (headTrace p).reverse.length=105 := by rw [List.length_reverse];cases p <;> rfl
  rw [At,l] at a
  rw [l] at b
  have g := (future_cons.mp b).1
  rw [show n+13=n+11+2 by omega,Growth.decode] at g
  have t (k : Nat) (f : k<2) :
      steps x 105 (n+13+k)=(Repeat.manyBits (headTrace p).reverse 1).testBit k := by
    have d : ∀r<2,drop x (n+13) r=(1:Nat).testBit r := by
      intro r hr
      rw [drop,Nat.add_assoc,h.head _ (by omega)]
      have v : r=0 ∨ r=1 := by omega
      rcases v with rfl|rfl <;> rfl
    change drop (steps x 105) (n+13) k=_
    rw [Repeat.before,a,fillLocalMany d _ _ f,Repeat.many_ok]
  have v : (Repeat.manyBits (headTrace p).reverse 1).testBit 1=true ∧
      (Repeat.manyBits (headTrace p).reverse 1).testBit 0=(!p) := by
    cases p <;> decide +kernel
  have z (c d p : Bool) (r : Growth.triple c d=secondTrit p) : d=(!p) ∧ (d || c)=true := by
    cases c <;> cases d <;> cases p <;> revert r <;> decide
  exact ⟨(t 1 (by decide)).trans v.1,(t 0 (by decide)).trans v.2,(z _ _ p g).1,(z _ _ p g).2⟩

theorem Ready.sample (h : Ready x n i s) (l : j≤i) :
    Sample (steps x (time j)) n (decide (j<i)) := by
  rw [time,steps_add,show decide (j<i)=decide (0<i-j) by simp;omega]
  exact now (h.panel.advance l)

end Higher.Shift

end Rule30.Grid.Revisit.Majority
