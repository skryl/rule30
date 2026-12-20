import Rule30.BobbinRelayRailTwinStageBoot
import Rule30.BobbinRelayRailTwinSample

/-!
The front selector is the next bit after the first low. The rear count
is separated by trit twelve of the first period after the shorter count.
That second observation uses the exponential inverse schedule.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Tape} {n i r : Nat} {a b : Bool}

theorem front_bit (h : Primed x (n+1) pulse (15*i) (marker a)) :
    atTime x (15*i+1) n=a := by
  rw [run_eq,steps_add,←forward_tick]
  change (state (push (push (steps x (15*i)))) (n+1)).bit=a
  cases a <;> rw [(future_cons.mp (future_cons.mp h.mark).2).1] <;> rfl

theorem front_count (h : Primed x (n+1) pulse (15*i) (marker a)) :
    Ahead x (n+1) i := by
  have e : past pulse (15*i)=train pulse [] i := by
    unfold past part
    rw [show 15*i%15=0 by omega,show 15*i/15=i by omega];rfl
  refine ⟨h.train.trans e,?_⟩
  cases a <;> exact (future_cons.mp h.mark).1

theorem rear_bit (h : At x (n+1) (train pulse (rear b) i)) (l : r≤i) :
    passes x (15*r+13) n=(r != i) := by
  induction r generalizing x i with
  | zero =>
    cases i with
    | zero =>
      have e : At x (n+1) before := (At.take (a:=before) (b:=tail b) h).1
      have z : state (passes x 12) (n+1)=cold :=
        (List.cons.inj (At.take (a:=before.take 12) (b:=[cold]) e).2).1
      change (state (passes x 12) (n+1)).bit=_
      rw [z];rfl
    | succ j =>
      have e := (At.take (a:=pulse) (b:=train pulse (rear b) j) h).1
      have z : state (passes x 12) (n+1)=hot :=
        (List.cons.inj (At.take (a:=pulse.take 12) (b:=[hot,warm,hot]) e).2).1
      change (state (passes x 12) (n+1)).bit=_
      rw [z];rfl
  | succ r ih =>
    cases i with
    | zero => omega
    | succ i =>
      have e := (At.take (a:=pulse) (b:=train pulse (rear b) i) h).2
      rw [show pulse.length=15 from rfl] at e
      rw [show 15*(r+1)+13=15+(15*r+13) by omega,passes_add,ih e (by omega)]
      by_cases j : r=i <;> simp [j]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
