import Rule30.BobbinRelayRailTwinPaceBoot
import Rule30.BobbinRelayRailTwinPaceLow
import Rule30.BobbinRelayRailTwinPaceHigh
import Rule30.BobbinRelayRailTwinSample

/-!
A persistent forward-speed bit on one unmodified Rule 30 orbit. Both
initial rows have identical periodic exteriors. At the same sequence of
ordinary, linearly spaced ticks a single ray separates the two recurrences.
This is a moving scheduled read, with no claim of a fixed halt detector.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Tape} {n i : Nat} {b : Bool}

theorem advance (hn : 2≤n) (h : Ready x n pulse (15*i) (marker b))
    (w : Window x n 708 record) :
    Ready x (n+708) pulse (15*(i+speed b)) (marker b) := by
  cases b
  · exact Low.active hn h w
  · exact High.active hn h w

theorem exactFront (h : Ready x n pulse (15*i) (marker b)) : Ahead x n i := by
  have e : past pulse (15*i)=train pulse [] i := by
    unfold past part
    rw [show 15*i%15=0 by omega,show 15*i/15=i by omega];rfl
  refine ⟨h.train.trans e,?_⟩
  cases b <;> exact (future_cons.mp h.mark).1

theorem iterate (h : Ready (steps x 15) n pulse (15*i) (marker b))
    (hn : 2≤n) (k : Nat) (w : ∀j<k,Window x (n+708*j) 708 record) :
    Ready (steps x 15) (n+708*k) pulse (15*(i+speed b*k)) (marker b) := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero];exact h
  | succ k ih =>
    have q := ih (fun j hj => w j (by omega))
    rw [Nat.mul_succ 708,Nat.mul_succ (speed b),←Nat.add_assoc,←Nat.add_assoc i]
    exact advance (by omega) q (present q.incoming (w k (by omega)))

def stock : Tape := fun i => record (i%708)
def start (b : Bool) := seed b stock
def base (b : Bool) := frame b stock
def ray (k : Nat) := 63+708*k
def time (k : Nat) := 15+495*k

theorem common (b : Bool) : Repeats (start b) 64 708 := by
  intro i hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_assoc]
  change drop (seed b stock) 64 (r+708)=drop (seed b stock) 64 r
  rw [seed,Rec.tail];simp [stock]

theorem always (b : Bool) (k : Nat) :
    Ready (base b) (ray k+1) pulse (15*(speed b*k)) (marker b) := by
  have w (j : Nat) (_ : j<k) : Window (start b) (64+708*j) 708 record := by
    intro i hi
    rw [Nat.add_assoc]
    change drop (seed b stock) 64 (708*j+i)=_
    rw [seed,Rec.tail,stock,show (708*j+i)%708=i by omega]
  rw [show ray k+1=64+708*k by unfold ray;omega]
  simpa only [Nat.zero_add] using
    iterate (x:=start b) (i:=0) (prepared b stock) (by decide) k w

theorem forward (b : Bool) (k : Nat) :
    Ahead (base b) (ray k+1) (speed b*k) := exactFront (always b k)

theorem contact (b : Bool) (k : Nat) (l : 0<k) :
    Rule30.run (row (start b)) (time k) (↑(time k)-↑(ray k))=(!b) := by
  have f := forward_sample (r:=33*k) (forward b k)
    (by cases b <;> unfold speed <;> simp <;> omega)
  have e : (33*k != speed b*k)=(!b) := by
    cases b
    · exact bne_iff_ne.mpr (show 33*k≠34*k by omega)
    · exact bne_self_eq_false _
  rw [e,run_eq,base,frame,←steps_add,←Nat.mul_assoc,←run_eq] at f
  simpa only [atTime,Cascade.frame,Int.zero_add,time,start] using f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
