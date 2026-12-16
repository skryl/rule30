import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapSource

/-!
A fixed number c of initial pairs generates exactly 2c letters.
The first m+1 pairs are C(x) A. The other pairs are A P. Thus
the generated pairs are U(x) P and A A respectively. A trailing
zero puts every subsequent letter into its shifted orientation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def initialRight (m j : Nat) := if j≤m then A else P
def initial (m : Nat) (b : Bool) (v : Stream) (j : Nat) : Nat → Tape
  | 0 => pack b []
  | k+1 => initialLeft m v j++(initialRight m j++initial m b v (j+1) k)
def input (c m : Nat) (b : Bool) (v : Stream) := initial m b v 0 c
def state (c m : Nat) (b : Bool) (v : Stream) (g : Nat) := source (input c m b v) (6*g)

def symbol (c m : Nat) (b : Bool) (v : Stream) (i : Nat) :=
  let j := if b then (i/2)%c else i/2
  if j≤m then v j else false

def letter (c m : Nat) (b : Bool) (v : Stream) (i : Nat) :=
  if i%2=0 then U (symbol c m b v i) else if i/2≤m then P else A

def series (c m : Nat) (b : Bool) (v : Stream) (i : Nat) : Nat → Tape
  | 0 => []
  | k+1 => letter c m b v i++series c m b v (i+1) k

def past (c m : Nat) (b : Bool) (v : Stream) (j : Nat) := series c m b v 0 (2*j)
def pending (c m : Nat) (b : Bool) (v : Stream) (j : Nat) :=
  initial m b v j (c-j)++past c m b v j

variable {n m c j i g : Nat} {v : Stream} {b : Bool}

theorem back (c m : Nat) (b : Bool) (v : Stream) (i j : Nat) :
    series c m b v i (j+1)=series c m b v i j++letter c m b v (i+j) := by
  induction j generalizing i with
  | zero => rw [series,series,series,List.append_nil,List.nil_append,Nat.add_zero]
  | succ j ih =>
    rw [series,ih,series,List.append_assoc,show i+1+j=i+(j+1) by omega]

theorem past_next (m : Nat) (b : Bool) (v : Stream) (h : j<c) :
    past c m b v (j+1)=past c m b v j++(cargo m v j++(if j≤m then [] else A)) := by
  rw [past,past,show 2*(j+1)=2*j+1+1 by omega,back,back c m b v 0 (2*j),
    Nat.zero_add,Nat.zero_add,List.append_assoc,letter,letter,if_pos (by omega),
    if_neg (by omega),show (2*j+1)/2=j by omega,symbol,
    show 2*j/2=j by omega,Nat.mod_eq_of_lt h,ite_self,cargo]
  by_cases p : j≤m
  · rw [if_pos p,if_pos p,if_pos p,if_pos p,List.append_nil]
  rw [if_neg p,if_neg p,if_neg p,if_neg p]
  rfl

theorem advance (c m : Nat) (b : Bool) (v : Stream) (g : Nat) :
    state c m b v (g+1)=after (state c m b v g) 6 := by
  rw [state,state,source,Nat.mul_succ,plus]

theorem start_pair (h : j<c) (m : Nat) (b : Bool) (v : Stream) :
    pending c m b v j=
      initialLeft m v j++(initialRight m j++(initial m b v (j+1) (c-(j+1))++past c m b v j)) := by
  rw [pending,show c-j=c-(j+1)+1 by omega,initial]
  simp only [List.append_assoc]

theorem send (j m : Nat) (v : Stream) (w : Tape) :
    after (cfg (2*j) (initialLeft m v j++w)) 6=
      cfg (2*j+1) (w++cargo m v j) := by
  rw [initialLeft,cargo]
  split
  · exact first (by omega) _ _
  exact second (g:=2*j) (by omega) false false w

theorem finish (j m : Nat) (w : Tape) :
    after (cfg (2*j+1) (initialRight m j++w)) 6=
      cfg (2*(j+1)) (w++(if j≤m then [] else A)) := by
  rw [show 2*(j+1)=2*j+1+1 by omega,initialRight]
  split
  · rw [List.append_nil]
    exact last (g:=2*j+1) (by omega) false w
  exact padding (g:=2*j+1) (by omega) false w

theorem middle (h : j<c) (m : Nat) (b : Bool) (v : Stream)
    (e : state c m b v (2*j)=cfg (2*j) (pending c m b v j)) :
    state c m b v (2*j+1)=cfg (2*j+1)
      (initialRight m j++((initial m b v (j+1) (c-(j+1))++past c m b v j)++cargo m v j)) := by
  rw [advance,e,start_pair h,send,List.append_assoc]

theorem before (b : Bool) (v : Stream) (h : j≤c) :
    state c m b v (2*j)=cfg (2*j) (pending c m b v j) := by
  induction j with
  | zero =>
    rw [pending,show past c m b v 0=[] from rfl,List.append_nil];rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,advance,middle (by omega) m b v (ih (by omega)),
      finish,show 2*j+1+1=2*(j+1) by omega,pending,past_next m b v (by omega)]
    simp only [List.append_assoc]

theorem generated (c m : Nat) (b : Bool) (v : Stream) :
    state c m b v (2*c)=cfg (2*c) (pack b (series c m b v 0 (2*c))) := by
  rw [before b v (Nat.le_refl _),pending,Nat.sub_self,initial,past]
  cases b <;> rfl

theorem written (a : Echo.room n (m+1) c) (b : Bool) (v : Stream) (h : j≤m) :
    writes (source (input c m b v) (12*j+(if v j then 5 else 4))) (U (v j)++P) := by
  have p : j<c := by unfold Echo.room at a;omega
  have f := before (m:=m) b v (Nat.le_of_lt p)
  rw [state,source] at f
  rw [show 12*j=6*(2*j) by omega,source,plus,f,start_pair p,initialLeft,if_pos h]
  exact add_first (by omega) _ _

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
