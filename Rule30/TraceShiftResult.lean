import Rule30.TraceShiftWords

/-!
A physical stream of writes on the orbit of the single black cell.
The assignment theorem counts the incoming words and outgoing
words separately. There is no choice of a new input during the run.
-/
namespace Rule30.TraceShift.Edge
open Counter (one tap clock ready increasing ready_mono)
open ClockPipeline (change)

def stream (e k i : Nat) := Carrier.ray one (arrival k (tap i)+e) (tap i)
def before (k i : Nat) := input one k (tap i)
def after (k i : Nat) := output one k (tap i)

variable {i j k K n : Nat}

theorem settled (hi : i<n) (h : Counter.start n≤k) : ready i≤arrival k (tap i) := by
  have z := ready_mono (show i≤n-1 by omega)
  unfold Counter.start at h
  unfold arrival
  omega

theorem splits (h : Counter.start n≤K) (e : Nat) : Splits (stream e) K n := by
  intro i hi k l
  have v : ready i≤arrival k (tap i)+e :=
    Nat.le_trans (settled hi (Nat.le_trans h l)) (Nat.le_add_right _ _)
  have m (j : Nat) : arrival (k+2^i) (tap j)+e=arrival k (tap j)+e+2^i := by
    unfold arrival;omega
  constructor
  · rw [stream,stream,m];exact (clock i).flip _ v
  intro j hj
  have u : ready i≤arrival k (tap j)+e := by
    have z := ready_mono (show i≤n-1 by omega)
    unfold Counter.start at h
    unfold arrival;omega
  rw [stream,stream,m]
  exact ((clock i).prior.later u) _ (by have := increasing hj;omega)

theorem words (h : Counter.start n≤K) (w : Nat → Bool) :
    Once before K n w ∧ Once after K n w := by
  have a : before=stream 0 := by funext k i;rw [before,read,stream,Nat.add_zero]
  have b : after=stream 1 := by funext k i;rw [after,written,stream]
  rw [a,b]
  exact ⟨unique (splits h 0) w,unique (splits h 1) w⟩

theorem chronological (h : i<j) (k : Nat) : arrival k (tap i)<arrival k (tap j) :=
  ordered (clock i) (clock j) (increasing h) k

theorem each (hi : i<n) (h : Counter.start n≤k) :
    let a := address k (tap i)
    let t := arrival k (tap i)
    (a=lane k ∨ a=lane k+1) ∧
    after k i=(target one k (tap i) ^^ before k i) ∧
    run (change (run one t) (a+t)) 1 (a+↑t-1)= !(after k i) := by
  have l := settled hi h
  refine ⟨pair _ _,transfer (clock i) l,?_⟩
  have e := effect (clock i) l
  unfold after output Ruler.frame
  rw [show address k (tap i)-2+↑(arrival k (tap i)+1:Nat)=
    address k (tap i)+↑(arrival k (tap i))-1 by omega]
  exact e

end Rule30.TraceShift.Edge
