import Rule30.CompassGrowthCounterRacePairTagShiftPayloadSource

/-!
Track a real FIFO through the initial pairs. The command
group in the second half of each pair is silent. The first
half generates either two letters from the payload choice or
one from an ordinary padding letter.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Tag

def value (m : Nat) (v : Stream) (g : Nat) :=
  (offer m v 0 g).getD false

def series (m : Nat) (v : Stream) (i : Nat) : Nat → Tape
  | 0 => []
  | j+1 => X (value m v i)++series m v (i+1) j

def initialLetter (m : Nat) (v : Stream) (j : Nat) :=
  if j≤m then C (v j) else A

def start (m : Nat) (v : Stream) (b : Bool) (j : Nat) : Nat → Tape
  | 0 => pack b []
  | k+1 => initialLetter m v j++(A++start m v b (j+1) k)

def input (n m : Nat) (b : Bool) (v : Stream) := start m v b 0 (count n m)
def state (n m : Nat) (b : Bool) (v : Stream) (g : Nat) := source (input n m b v) (6*g)
def produced (m j : Nat) := j+min j (m+1)
def past (m : Nat) (v : Stream) (j : Nat) := series m v 0 (produced m j)
def cargo (m : Nat) (v : Stream) (j : Nat) := if j≤m then X (v j)++A else A
def tail (n m : Nat) (b : Bool) (v : Stream) (j : Nat) :=
  start m v b j (count n m-j)++past m v j

variable {n m j i g : Nat} {v : Stream} {b : Bool}

theorem last (m : Nat) (v : Stream) (i j : Nat) :
    series m v i (j+1)=series m v i j++X (value m v (i+j)) := by
  induction j generalizing i with
  | zero => rw [series,series,series,List.append_nil,List.nil_append,Nat.add_zero]
  | succ j ih =>
    rw [series,ih,series,List.append_assoc,show i+1+j=i+(j+1) by omega]

theorem right (m : Nat) (v : Stream) (l : 2*m<i) : value m v i=false := by
  rw [value,offer,if_neg (by omega)]
  rfl

theorem past_next (m : Nat) (v : Stream) (j : Nat) :
    past m v (j+1)=past m v j++cargo m v j := by
  rw [past,past,cargo]
  split
  · rename_i l
    have a : value m v (2*j)=v j := by
      rw [value,offer,if_pos (by omega),show (2*j-0)/2=j by omega];rfl
    have c : value m v (2*j+1)=false := by rw [value,offer,if_neg (by omega)];rfl
    rw [show produced m (j+1)=2*j+1+1 by unfold produced;omega,
      show produced m j=2*j by unfold produced;omega,last,last m v 0 (2*j),
      Nat.zero_add,Nat.zero_add,a,c,List.append_assoc]
    rfl
  rw [show produced m (j+1)=produced m j+1 by unfold produced;omega,last,
    right _ _ (by unfold produced;omega)]
  rfl

theorem produce (m : Nat) (v : Stream) (j : Nat) (w : Tape) :
    after (cfg (2*j) (initialLetter m v j++w)) 6 =
      cfg (2*j+1) (w++cargo m v j) := by
  rw [initialLetter,cargo]
  split
  · exact write j (v j) w
  have e := consume (2*j) false false w
  rw [drip,if_pos (by simp)] at e
  exact e

theorem pass (j : Nat) (w : Tape) :
    after (cfg (2*j+1) (A++w)) 6=cfg (2*(j+1)) w := by
  have e := consume (2*j+1) false false w
  rw [drip,if_neg (by simp),List.append_nil,show 2*j+1+1=2*(j+1) by omega] at e
  exact e

theorem advance (n m : Nat) (b : Bool) (v : Stream) (g : Nat) :
    state n m b v (g+1)=after (state n m b v g) 6 := by
  rw [state,state,source,Nat.mul_succ,plus]

theorem split (l : j<count n m) (b : Bool) (v : Stream) :
    tail n m b v j=
      initialLetter m v j++(A++(start m v b (j+1) (count n m-(j+1))++past m v j)) := by
  rw [tail,show count n m-j=count n m-(j+1)+1 by omega,start]
  simp only [List.append_assoc]

theorem mid (l : j<count n m) (b : Bool) (v : Stream)
    (e : state n m b v (2*j)=cfg (2*j) (tail n m b v j)) :
    state n m b v (2*j+1)=cfg (2*j+1) (A++tail n m b v (j+1)) := by
  rw [advance,e,split l,produce,tail,past_next]
  simp only [List.append_assoc]

theorem before (l : j≤count n m) (b : Bool) (v : Stream) :
    state n m b v (2*j)=cfg (2*j) (tail n m b v j) := by
  induction j with
  | zero =>
    rw [tail,show past m v 0=[] from rfl,List.append_nil]
    rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,advance,mid (by omega) b v (ih (by omega)),pass]
    rw [show 2*j+1+1=2*(j+1) by omega]

theorem middle (l : j<count n m) (b : Bool) (v : Stream) :
    state n m b v (2*j+1)=cfg (2*j+1) (A++tail n m b v (j+1)) :=
  mid l b v (before (by omega) b v)

theorem writes (a : room n m) (l : j≤m) (b : Bool) (v : Stream) :
    let c := source (input n m b v) (12*j+(if v j then 5 else 4))
    c.tape.head?=some true ∧ program.rules c.phase=X (v j)++A ∧
    (CTS.next c).tape=c.tape.tail++(X (v j)++A) := by
  have p : j<count n m := by have := a.counts;omega
  dsimp only
  rw [show 12*j=6*(2*j) by omega,source,plus]
  have f := before (Nat.le_of_lt p) b v
  rw [state,source] at f
  rw [f,split p,initialLetter,if_pos l]
  exact write_at _ _ _

theorem generated (a : room n m) (b : Bool) (v : Stream) :
    state n m b v (2*count n m)=cfg (2*count n m) (pack b (series m v 0 (block n))) := by
  have h : produced m (count n m)=block n := by
    have := a.counts;unfold produced;omega
  rw [before (Nat.le_refl _),tail,Nat.sub_self,start,past,h]
  cases b <;> rfl

end Tag

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
