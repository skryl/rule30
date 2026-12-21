import Rule30.GridRevisitMajorityHigherScanRead
import Rule30.Diagonal

/-!
A second live pair follows the sweep. With the positive marker its normal state is a period-two oscillator after one startup tick. The first nonzero memory digit forces a failure of this local transition on the next tick.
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

namespace Higher.Lever.Sweep
open Field.Crystal

variable {x : Tape} {n i j k a t : Nat}

def signal (x : Tape) (n i t : Nat) : Diagonal.Digit :=
  (steps x (beginAt i+t) (n+12+2*t),steps x (beginAt i+t) (n+11+2*t))
def oscillator (x : Tape) (n i t : Nat) : Diagonal.Digit :=
  (steps x (beginAt i+t) (n+10+2*t),steps x (beginAt i+t) (n+9+2*t))
def beat (q : Diagonal.Digit) : Diagonal.Digit := (false,!(q.1 || q.2))
def Alarm (x : Tape) (n i t : Nat) :=
  oscillator x n i (t+1)≠beat (oscillator x n i t)

theorem pair (x : Tape) (n i t : Nat) :
    signal x n i (t+1)=(sample x n i (2*t+1),sample x n i (2*t)) := by
  rw [signal,sample,sample,show tick (2*t+1)=t+1 by unfold tick;omega,
    show tick (2*t)=t+1 by unfold tick;omega,
    show ray n (2*t+1)=n+12+2*(t+1) by unfold ray;omega,
    show ray n (2*t)=n+11+2*(t+1) by unfold ray;omega]

theorem step (x : Tape) (n i t : Nat) :
    oscillator x n i (t+1)=Diagonal.send (signal x n i t) (oscillator x n i t) := by
  rw [oscillator,oscillator,signal,Nat.add_comm t 1,
    show beginAt i+(1+t)=beginAt i+t+1 by omega,steps,
    show n+10+2*(1+t)=n+10+2*t+2 by omega,
    show n+9+2*(1+t)=n+9+2*t+2 by omega,push,push,
    show n+10+2*t+2=n+12+2*t by omega,show n+10+2*t+1=n+11+2*t by omega,
    show n+9+2*t+2=n+11+2*t by omega,show n+9+2*t+1=n+10+2*t by omega]
  rfl

theorem change (x : Tape) (n i t : Nat) :
    Alarm x n i t ↔ signal x n i t≠(true,true) := by
  have e (u q : Diagonal.Digit) : Diagonal.send u q≠beat q ↔ u≠(true,true) := by
    rcases u with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [Alarm,step,e]

theorem untouchedBeat (q : Quiet x n i false (2*t+2)) : ¬Alarm x n i (t+1) := by
  rw [change,pair,q _ (by omega),q _ (by omega)]
  simp

theorem exact (x : Tape) (n i t : Nat) :
    Alarm x n i (t+1) ↔ sample x n i (2*t)=false ∨ sample x n i (2*t+1)=false := by
  rw [change,pair]
  cases sample x n i (2*t) <;> cases sample x n i (2*t+1) <;> decide

theorem silent (h : Ready x n i false) :
    (∀t,¬Alarm x n i (t+1)) ↔ i=0 := by
  rw [←zero h.floor h.arrival h.memory]
  constructor
  · intro e j
    have d := e (j/2)
    rw [change,pair,Decidable.not_not] at d
    by_cases l : j=2*(j/2)
    · have g : sample x n i (2*(j/2))=true := congrArg Prod.snd d
      rwa [←l] at g
    have g := congrArg Prod.fst d
    exact (show sample x n i j=true from by rw [←show 2*(j/2)+1=j by omega];exact g)
  intro u t
  exact untouchedBeat (fun j _ => u j)

theorem fire (h : Ready x n (power k (2*a+1)) false) :
    let i := power k (2*a+1)
    (∀t<index k/2,¬Alarm x n i (t+1)) ∧ Alarm x n i (index k/2+1) := by
  obtain ⟨e,q⟩ := first h.floor h.arrival h.memory
  dsimp only
  refine ⟨fun t l => untouchedBeat (fun j g => e j (by omega)),?_⟩
  rw [exact]
  by_cases l : 2*(index k/2)=index k
  · exact .inl (by rw [l];exact q)
  exact .inr (by rw [show 2*(index k/2)+1=index k by omega];exact q)

theorem rhythm (h : Ready x n i false) (g : ∀r≤t,¬Alarm x n i (r+1)) :
    oscillator x n i (t+2)=(false,odd t) := by
  induction t with
  | zero =>
    have u : oscillator x n i 2=beat (oscillator x n i 1) := Decidable.not_not.mp (g 0 (by omega))
    have y : signal x n i 0=(true,false) := by
      obtain ⟨s,d,_⟩ := seed h.floor h.arrival h.memory
      exact Prod.ext d s
    rw [u,step x n i 0,y]
    generalize oscillator x n i 0=q
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> decide
  | succ t ih =>
    have u : oscillator x n i (t+1+2)=beat (oscillator x n i (t+2)) :=
      Decidable.not_not.mp (g (t+1) (by omega))
    rw [u,ih (fun r l => g r (by omega)),beat]
    simp [odd]
    by_cases l : t%2=1 <;> simp [l] <;> omega

end Higher.Lever.Sweep

end Rule30.Grid.Revisit.Majority
