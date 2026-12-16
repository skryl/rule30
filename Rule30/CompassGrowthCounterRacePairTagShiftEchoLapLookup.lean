import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapClock

/-!
One observer pulse reports two blocks of six ordinary command
heads. The mode saturates after two meetings with the front.
The previous two data samples give local gate and value. After
the first return the clock's polarity selects the orientation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
open Cursor

def compose (s : Stage) (tilt gate x : Bool) : Tape × Tape :=
  match s with
  | .original => if gate then (C x,A) else (A,P)
  | .child => (showWord tilt (U (gate && x)),showWord tilt (if gate then P else A))
  | .loop => (showWord tilt (U (tilt && gate && x)),showWord tilt A)

def wanted (c m : Nat) (b : Bool) (v : Stream) (g : Nat) :=
  (want c m b v g,want c m b v (g+1))

def readAt (r : Nat → Row) (s : Cursor.State) (t : Nat) (tilt : Bool) :=
  compose s.age tilt (inside s && r t s.q) (r (t+1) (Cursor.advance s).q)

def startAt (n m c : Nat) := Cursor.launch (Payload.port n (m+1)) m c

variable {n m c j k t : Nat} {b : Bool} {v : Stream} {r : Nat → Row}

theorem initial_pair (l : j<c) (m : Nat) (b : Bool) (v : Stream) :
    wanted c m b v (group c j 0)=compose .original false (decide (j≤m)) (v j) := by
  rw [group,Nat.mul_zero,Nat.zero_add,wanted,want,want,if_pos (by omega),
    if_pos (by omega),if_pos (by omega),if_neg (by omega),
    show 2*j/2=j by omega,show (2*j+1)/2=j by omega,initialLeft,initialRight]
  by_cases e : j≤m <;> simp [compose,e]

theorem next_pair (a : room n (m+1) c) (l : j<c) (b : Bool) (v : Stream) (k : Nat) :
    wanted c m b v (group c j (k+1))=
      compose (stage (k+1)) b (decide (j≤m)) (v j) := by
  unfold room at a
  have e : group c j (k+1)=2*c+(2*(c*k)+2*j) := by
    rw [group,Nat.mul_succ,Nat.mul_assoc]
    omega
  rw [e,wanted,want,want,if_neg (by omega),if_neg (by omega),
    Nat.add_sub_cancel_left,Nat.add_assoc (2*c),Nat.add_sub_cancel_left,letter,letter,
    if_pos (by omega),if_neg (by omega),
    show (2*(c*k)+2*j+1)/2=c*k+j by omega,symbol,
    show (2*(c*k)+2*j)/2=c*k+j by omega,Nat.add_comm (c*k),Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt l]
  cases k with
  | zero =>
    by_cases p : j≤m <;> simp [compose,stage,p,A]
  | succ k =>
    rw [Nat.mul_succ,if_neg (by omega : ¬j+(c*k+c)≤m)]
    cases b <;> by_cases p : j≤m <;> simp [compose,stage,p,A,show ¬j+(c*k+c)≤m by omega]

theorem pair_rule (a : room n (m+1) c) (l : j<c) (b : Bool) (v : Stream) (k : Nat) :
    wanted c m b v (group c j k)=
      compose (stage k) (turn c b (delay c*k+22*j)) (decide (j≤m)) (v j) := by
  rw [turn]
  cases k with
  | zero =>
    rw [decide_eq_false (by unfold delay;omega),Bool.and_false]
    exact initial_pair l _ _ _
  | succ k =>
    rw [Nat.mul_succ,decide_eq_true (by omega),Bool.and_true]
    exact next_pair a l _ _ _

theorem gate (a : prepared n m c b v) (l : j≤m) (k : Nat) :
    run (row n m c b v) (delay c*k+22*j) (site n m c k)=true := by
  rw [site,station,Payload.arrive (Payload.multiple a.2 k) (by unfold Payload.span;omega),
    row,Echo.board,Payload.loaded _ _ _ (by unfold Payload.span;omega),
    Payload.strip,decide_eq_true (by unfold Payload.used;omega),if_pos rfl,
    Payload.message,if_pos (by omega)]

theorem pair_hit (p : 2*(m+1)≤c) (l : j≤m) (k : Nat)
    (g : r (delay c*k+22*j) (site n m c k)=true) (tilt : Bool) :
    let t := delay c*k+22*j
    readAt r (walk (startAt n m c) t) t tilt=
      compose (stage k) tilt true (contact r n m c j k) := by
  dsimp only
  have q := Cursor.pair (x:=Payload.port n (m+1)) (k:=k) p j (by omega)
  dsimp only at q
  rw [readAt,startAt,q.1,q.2.1,decide_eq_true l,(q.2.2 l).1,(q.2.2 l).2,contact,
    time_eq,←Nat.add_assoc,site,station]
  rw [site,station] at g
  rw [g,Bool.and_true]

theorem pair_lookup (a : prepared n m c b v) (p : 2*(m+1)≤c) (l : j<c) (k : Nat) :
    let t := delay c*k+22*j
    let s := walk (startAt n m c) t
    readAt (run (row n m c b v)) s t (turn c b t)=wanted c m b v (group c j k) := by
  dsimp only
  rw [pair_rule a.1 l]
  by_cases h : j≤m
  · rw [pair_hit p h k (gate a h k),raw a h,decide_eq_true h]
  have q := Cursor.pair (x:=Payload.port n (m+1)) (k:=k) p j l
  dsimp only at q
  rw [readAt,startAt,q.1,q.2.1,decide_eq_false h,Bool.false_and]
  cases stage k <;> simp [compose]

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
