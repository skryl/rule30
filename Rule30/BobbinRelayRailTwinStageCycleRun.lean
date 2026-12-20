import Rule30.BobbinRelayRailTwinStageCycle

/-!
Repeating the same zero circuit returns the live count to its own input.
The raw sample alternates for positive k. Different starting headers
share the entire stock and the same growing sequence of read dates.
The schedule depends on the program, with exponential gaps.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero.Cycle
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

def header (b : Bool) := if b then 0x3f1ad1 else 0x477800
def initial (a b : Bool) (k j : Nat) :=
  Rec.concat (header b).testBit 26 (material a k j)

def count (b : Bool) (k : Nat) : Nat → Nat
  | 0 => b.toNat
  | r+1 => result k (count b k r)

def port (k j r : Nat) := 25+span k j*r
def spent (k j r : Nat) := cost k j*r
def room (k j r : Nat) := port k j (r+1)+1
def clock (k j r : Nat) := date (room k j r) (spent k j r+1)
def site (k j r : Nat) : Int := ↑(clock k j r)-↑(port k j r)

theorem init (a b : Bool) (k j : Nat) :
    At (initial a b k j) 26 (Short.line b.toNat) ∧
    drop (initial a b k j) 26=material a k j := by
  have h : ∀i<26,initial a b k j i=(header b).testBit i := fun i hi => if_pos hi
  refine ⟨(Profile.launch h _).trans ?_,Rec.tail _ _ _⟩
  cases b <;> decide +kernel

theorem common (a : Bool) (k j : Nat) :
    ∃m p,0<p ∧ ∀ b,Repeats (initial a b k j) m p := by
  obtain ⟨m,p,h,_,e⟩ := periodic a k j
  exact ⟨26+m,p,h,fun b => joinRepeats e _ 26⟩

theorem execute (a b : Bool) (k j r : Nat) :
    At (passes (initial a b k j) (spent k j r)) (port k j r+1) (Short.line (count b k r)) ∧
    drop (passes (initial a b k j) (spent k j r)) (port k j r+1)=material a k j := by
  induction r with
  | zero => exact init a b k j
  | succ r ih =>
    have h := close ih.1 (ih.2.trans (expose a k j))
    rw [show spent k j (r+1)=spent k j r+cost k j by unfold spent;rw [Nat.mul_succ],
      show port k j (r+1)+1=port k j r+1+span k j by unfold port;rw [Nat.mul_succ];omega,
      passes_add,count]
    exact h

theorem bound (k j : Nat) : cost k j<span k j := by
  simp [span,cost,baseline,Turn.back,rate];omega

theorem space (k j r : Nat) :
    spent k j r+1+cost k j≤room k j r ∧ port k j r<room k j r ∧
    room k j r<room k j (r+1) := by
  have l := bound k j
  have u := Nat.mul_le_mul_right r (Nat.le_of_lt l)
  unfold room spent port
  rw [Nat.mul_succ (span k j) (r+1),Nat.mul_succ]
  omega

theorem ordered (k j r : Nat) : clock k j r < clock k j (r+1) := by
  have h := space k j r
  rw [clock,clock,show spent k j (r+1)+1=spent k j r+1+cost k j by
    unfold spent;rw [Nat.mul_succ];omega]
  exact (Rec.elapsed (fun _ => false) _ _ _ _ _ h.1 h.2.2 h.2.1).1

theorem read (a b : Bool) (k j r : Nat) :
    Rule30.run (row (initial a b k j)) (clock k j r) (site k j r)=(count b k r==0) := by
  have h := space k j r
  have t := observe (initial a b k j) (room k j r) (spent k j r+1) (port k j r)
    (by omega) h.2.1
  rw [passes_add,rear_sample (r:=0) (execute a b k j r).1 (Nat.zero_le _),
    show (0 == count b k r)=(count b k r==0) by cases count b k r <;> rfl] at t
  simpa only [site,clock,atTime,Cascade.frame,Int.zero_add] using t

theorem next (a b : Bool) (k j r : Nat) (p : 0<k) :
    Rule30.run (row (initial a b k j)) (clock k j (r+1)) (site k j (r+1))=
      (!Rule30.run (row (initial a b k j)) (clock k j r) (site k j r)) := by
  rw [read,read,count,result]
  by_cases h : count b k r=0
  · simp [h,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt p)]
  rw [if_neg h,beq_eq_false_iff_ne.mpr h];rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero.Cycle
