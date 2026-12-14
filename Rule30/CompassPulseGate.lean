import Rule30.CompassPulseLoad

/-!
At a common, linear time in the word length, the zero test is
present twice in neighboring physical cells. The same receiver
state is present below both copies for every choice of the input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse.Job
open Ruler (frame add)
variable (q : Job)

def decision (b : Nat) := frame (q.install b) q.K
def carry (b : Nat) := q.read b (q.r-1)

theorem lower (b : Nat) (j : Int) (l : q.low≤j) (u : j<q.w) :
    q.decision b j=q.target b j := by
  have e := q.reaches
  rw [decision,←q.prepared b j l]
  exact cone (fun i _ hi => q.before b i (by omega))

theorem bank (b : Nat) (j : Int) (l : q.low≤j) (u : j≤q.r) :
    q.decision b j=q.read b j := by
  have s := q.span
  rw [q.lower b j l (by omega),target,if_neg (by omega),if_pos u]

theorem flag (b : Nat) :
    q.decision b q.w=zero q.a ∧ q.decision b (q.w+1)=zero q.a := by
  have s := q.ordering
  cases z : zero q.a with
  | false =>
    have m := suppress z q.reaches (q.pulse b) (q.before b) (q.loaded b)
    have e (j : Int) (l : q.w≤j) (u : j≤q.w+1) : q.decision b j=false := by
      refine (m j u).trans ((q.prepared b j (by omega)).trans ?_)
      rw [target,if_neg (by omega),if_neg (by omega)]
    exact ⟨e _ (by omega) (by omega),e _ (by omega) (by omega)⟩
  | true =>
    rw [decision,q.active _ z]
    exact transmit q.a q.reaches (q.source b) (fun i h => q.gap b i (by omega))

theorem socket (b : Nat) :
    Socket (q.decision b) q.r q.w (zero q.a) (parity b) (q.carry b) := by
  have o := q.ordering
  refine ⟨q.span,(q.flag b).1,(q.flag b).2,?_,?_,?_⟩
  · intro j a e
    rw [q.lower b j (by omega) e,target,if_neg (by omega),if_neg (by omega)]
  · rw [q.bank b _ (by omega) (by omega),q.literal]
  exact q.bank b _ (by omega) (by omega)

theorem write (b : Nat) :
    frame (q.install b) (q.K+q.delay) q.r=(parity b ^^ zero q.a) ∧
    frame (q.install b) (q.K+2) (q.r-1)=(q.carry b ^^ (zero q.a && !parity b)) := by
  rw [add,add]
  exact (q.socket b).writes

/-- In the comparison without the incident pulse, all words leave
the receiver untouched at the time of the parity write. -/
theorem absent (b : Nat) :
    frame (q.reference b) (q.K+q.delay) q.r=parity b := by
  have o := q.ordering
  have gap (j : Int) (l : q.r<j) (u : j≤q.w+1) : frame (q.reference b) q.K j=false := by
    rw [q.prepared b j (by omega),target,if_neg (by omega),if_neg (by omega)]
  have s : Socket (frame (q.reference b) q.K) q.r q.w false (parity b) (q.carry b) := by
    refine ⟨q.span,gap _ (by omega) (by omega),gap _ (by omega) (by omega),
      fun j l u => gap _ l (by omega),?_,?_⟩
    · rw [q.prepared b _ (by omega),target,if_neg (by omega),if_pos (by omega),q.literal]
    rw [q.prepared b _ (by omega),target,if_neg (by omega),if_pos (by omega),carry]
  rw [add]
  exact s.writes.1.trans (by simp)

end Rule30.Rotor.Front.Pair.Compass.Pulse.Job
