import Rule30.CompassGrowthCounterRacePairTagShiftPayloadBoard

/-!
Each site sends a packet on the first group of each pair.
A latch closes on the last packet. No length, start time,
or external count is used for parsing the samples.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload

def lane (z : Row) (X : Int) : Stream := fun t => run z t X

def closed (f : Stream) : Nat → Bool
  | 0 => false
  | g+1 => closed f g || f (11*g+2)

def sample (f : Stream) (t : Nat) (shut : Bool) : Option Bool :=
  if shut then none else if f t then some (f (t+1)) else none

def packet (f : Stream) (g : Nat) := sample f (11*g) (closed f g)

def offer (m : Nat) (v : Stream) (s g : Nat) :=
  if s≤g ∧ g≤s+2*m ∧ (g-s)%2=0 then some (v ((g-s)/2)) else none

structure Burst (f : Stream) (m : Nat) (v : Stream) (s : Nat) : Prop where
  before : ∀t<11*s,f t=false
  during : ∀t<span m,used t → f (11*s+t)=message m v t

variable {n m g s j t : Nat} {v f : Stream} {b : Bool}

theorem Burst.seal (h : Burst f m v s) (g : Nat) :
    closed f g=decide (s+2*m<g) := by
  induction g with
  | zero => simp [closed]
  | succ g ih =>
    rw [closed,ih]
    by_cases l : s+2*m<g
    · rw [decide_eq_true l,decide_eq_true (by omega),Bool.true_or]
    rw [decide_eq_false l,Bool.false_or]
    by_cases e : g<s
    · rw [h.before _ (by omega),decide_eq_false (by omega)]
    rw [show 11*g+2=11*s+(11*(g-s)+2) by omega,h.during _ (by unfold span;omega) (by unfold used;omega),message,
      if_neg (by omega),if_neg (by omega)]
    congr 1;apply propext;omega

theorem Burst.packets (h : Burst f m v s) (g : Nat) :
    packet f g=offer m v s g := by
  rw [packet,sample,h.seal,offer]
  by_cases l : s+2*m<g
  · rw [decide_eq_true l,if_pos rfl,if_neg (by omega)]
  rw [decide_eq_false l,if_neg (by decide)]
  by_cases e : g<s
  · rw [h.before _ (by omega),if_neg (by omega : ¬(s≤g ∧ g≤s+2*m ∧ (g-s)%2=0))];rfl
  rw [show 11*g=11*s+11*(g-s) by omega,h.during _ (by unfold span;omega) (by unfold used;omega),message]
  by_cases p : (g-s)%2=0
  · rw [if_pos (by omega : (11*(g-s))%22=0),if_pos rfl,if_pos (by omega),Nat.add_assoc,
      h.during _ (by unfold span;omega) (by unfold used;omega),message,if_neg (by omega),if_pos (by omega),
      show (11*(g-s)+1)/22=(g-s)/2 by omega]
  rw [if_neg (by omega : ¬(11*(g-s))%22=0),if_neg (by omega : ¬(11*(g-s))%22=1),decide_eq_false (by omega),
    if_neg (by omega : ¬(s≤g ∧ g≤s+2*m ∧ (g-s)%2=0))]
  rfl

theorem inputs (n m : Nat) (b : Bool) (v : Stream) :
    Burst (lane (boardFor n m b v) (port n m)) m v 0 := by
  refine ⟨fun _ h => by omega,?_⟩
  intro t l p
  rw [Nat.mul_zero,Nat.zero_add,lane,boardFor,loaded _ _ _ l,strip,decide_eq_true p,if_pos rfl]

theorem outputs (a : ready n m b v) :
    Burst (lane (boardFor n m b v) (farPort n m)) m v (2*count n m) := by
  constructor
  · intro t l
    apply outside (isolated a.1 b v) t
    unfold farPort gap;omega
  intro t l p
  rw [show 11*(2*count n m)=gap n m by unfold gap;omega,lane,a.2 t l p,boardFor,
    loaded _ _ _ l,strip,decide_eq_true p,if_pos rfl]

theorem arrives_at (a : ready n m b v) (l : j≤m) :
    let z := boardFor n m b v
    run z (22*j+1) (port n m)=v j ∧
    run z (gap n m+(22*j+1)) (farPort n m)=v j := by
  dsimp only
  have p : 22*j+1<span m := by unfold span;omega
  have h : used (22*j+1) := by unfold used;omega
  rw [a.2 _ p h,boardFor,loaded _ _ _ p,strip,decide_eq_true h,if_pos rfl,message,
    if_neg (by omega),if_pos (by omega),show (22*j+1)/22=j by omega]
  exact ⟨rfl,rfl⟩

theorem interrupt (a : ready n m b v) (l : j≤m) {d : Nat} (u : d≤gap n m) :
    let z := boardFor n m b v
    let t := 22*j+1+d
    let w := flip (run z t) (port n m+↑d)
    (∀k<gap n m-d,run w k (farPort n m)=run z (t+k) (farPort n m)) ∧
    run w (gap n m-d) (farPort n m)≠v j := by
  have h := causal_at (X:=port n m) (t:=22*j+1) (z:=boardFor n m b v) (D:=gap n m)
    (a.2 _ (by unfold span;omega) (by unfold used;omega)) u
  dsimp only at h
  rw [(arrives_at a l).1] at h
  exact h

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
