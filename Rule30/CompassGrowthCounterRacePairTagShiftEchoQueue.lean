import Rule30.CompassGrowthCounterRacePairTagShiftEchoSource

/-!
The input contains payload pairs C(x) A, then padding pairs A P,
and one final A A. Each pair generates two six-bit letters except
the last pair, which generates one. The optional trailing zero
rotates both subsequent intakes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo

def initialLeft (m : Nat) (v : Stream) (j : Nat) := if j≤m then C (v j) else A
def initialRight (c m j : Nat) := if m<j ∧ j+1<c then P else A
def initial (c m : Nat) (b : Bool) (v : Stream) (j : Nat) : Nat → Tape
  | 0 => pack b []
  | k+1 => initialLeft m v j++(initialRight c m j++initial c m b v (j+1) k)
def input (c m : Nat) (b : Bool) (v : Stream) := initial c m b v 0 c
def state (c m : Nat) (b : Bool) (v : Stream) (g : Nat) := source (input c m b v) (6*g)

def letter (c m : Nat) (v : Stream) (i : Nat) :=
  if i<2*(m+1) then if i%2=0 then U (v (i/2)) else P
  else if 2*c-1≤i ∧ i≤2*c-1+2*m ∧ i%2=1 then V (v ((i-(2*c-1))/2)) else A

def series (c m : Nat) (v : Stream) (i : Nat) : Nat → Tape
  | 0 => []
  | k+1 => letter c m v i++series c m v (i+1) k

def produced (c j : Nat) := if j<c then 2*j else 2*c-1
def past (c m : Nat) (v : Stream) (j : Nat) := series c m v 0 (produced c j)
def pending (c m : Nat) (b : Bool) (v : Stream) (j : Nat) :=
  initial c m b v j (c-j)++past c m v j

variable {n m c j i g : Nat} {v : Stream} {b : Bool}

theorem back (c m : Nat) (v : Stream) (i j : Nat) :
    series c m v i (j+1)=series c m v i j++letter c m v (i+j) := by
  induction j generalizing i with
  | zero => rw [series,series,series,List.append_nil,List.nil_append,Nat.add_zero]
  | succ j ih =>
    rw [series,ih,series,List.append_assoc,show i+1+j=i+(j+1) by omega]

def cargo (m : Nat) (v : Stream) (j : Nat) := if j≤m then U (v j)++P else A

theorem past_next (a : room n m c) (v : Stream) (h : j<c) :
    past c m v (j+1)=past c m v j++(cargo m v j++(if m<j ∧ j+1<c then A else [])) := by
  unfold room at a
  rw [past,past,produced,produced,if_pos h,cargo]
  by_cases e : j+1<c
  · rw [if_pos e,show 2*(j+1)=2*j+1+1 by omega,back,back c m v 0 (2*j),
      Nat.zero_add,Nat.zero_add,List.append_assoc,letter,letter]
    by_cases l : j≤m
    · rw [if_pos l,if_neg (by omega : ¬(m<j ∧ j+1<c)),List.append_nil,
        if_pos (by omega),if_pos (by omega),if_pos (by omega),if_neg (by omega),
        show 2*j/2=j by omega]
    rw [if_neg l,if_pos (by omega : m<j ∧ j+1<c),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [if_neg e,if_neg (by omega : ¬j≤m),if_neg (by omega : ¬(m<j ∧ j+1<c)),
    List.append_nil,show 2*c-1=2*j+1 by omega,back,Nat.zero_add,letter,
    if_neg (by omega),if_neg (by omega)]

theorem advance (c m : Nat) (b : Bool) (v : Stream) (g : Nat) :
    state c m b v (g+1)=after (state c m b v g) 6 := by
  rw [state,state,source,Nat.mul_succ,plus]

theorem start_pair (h : j<c) (m : Nat) (b : Bool) (v : Stream) :
    pending c m b v j=
      initialLeft m v j++(initialRight c m j++(initial c m b v (j+1) (c-(j+1))++past c m v j)) := by
  rw [pending,show c-j=c-(j+1)+1 by omega,initial]
  simp only [List.append_assoc]

theorem send (j m : Nat) (v : Stream) (w : Tape) :
    after (cfg (2*j) (initialLeft m v j++w)) 6=
      cfg (2*j+1) (w++cargo m v j) := by
  rw [initialLeft,cargo]
  split
  · exact first (by omega) _ _
  exact second (g:=2*j) (by omega) false false w

theorem finish (c j m : Nat) (w : Tape) :
    after (cfg (2*j+1) (initialRight c m j++w)) 6=
      cfg (2*(j+1)) (w++(if m<j ∧ j+1<c then A else [])) := by
  rw [show 2*(j+1)=2*j+1+1 by omega,initialRight]
  split
  · exact padding (g:=2*j+1) (by omega) false w
  rw [List.append_nil]
  exact last (g:=2*j+1) (by omega) false false w

theorem middle (h : j<c) (m : Nat) (b : Bool) (v : Stream)
    (e : state c m b v (2*j)=cfg (2*j) (pending c m b v j)) :
    state c m b v (2*j+1)=cfg (2*j+1)
      (initialRight c m j++((initial c m b v (j+1) (c-(j+1))++past c m v j)++cargo m v j)) := by
  rw [advance,e,start_pair h,send,List.append_assoc]

theorem before (a : room n m c) (b : Bool) (v : Stream) (h : j≤c) :
    state c m b v (2*j)=cfg (2*j) (pending c m b v j) := by
  induction j with
  | zero =>
    have q : past c m v 0=[] := by
      rw [past,produced,if_pos (by unfold room at a;omega)];rfl
    rw [pending,q,List.append_nil];rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,advance,middle (by omega) m b v (ih (by omega)),
      finish,show 2*j+1+1=2*(j+1) by omega,pending,past_next a v (by omega)]
    simp only [List.append_assoc]

theorem generated (a : room n m c) (b : Bool) (v : Stream) :
    state c m b v (2*c)=cfg (2*c) (pack b (series c m v 0 (2*c-1))) := by
  rw [before a b v (Nat.le_refl _),pending,Nat.sub_self,initial,past,produced,if_neg (by omega)]
  cases b <;> rfl

theorem written (a : room n m c) (b : Bool) (v : Stream) (h : j≤m) :
    writes (source (input c m b v) (12*j+(if v j then 5 else 4))) (U (v j)++P) := by
  have p : j<c := by unfold room at a;omega
  have f := before a b v (Nat.le_of_lt p)
  rw [state,source] at f
  rw [show 12*j=6*(2*j) by omega,source,plus,f,start_pair p,initialLeft,if_pos h]
  exact add_first (by omega) _ _

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
