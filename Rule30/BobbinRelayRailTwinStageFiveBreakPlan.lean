import Rule30.BobbinRelayRailTwinStageFiveBreakRun
import Rule30.BobbinRelayRailTwinStageCycle

/-!
The two records can be interchanged on the same linear grid. A common
prefix of 4m records hides the operand in the four-state cycle. The
later branch either preserves the visible alternation or fixes it high.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

theorem localCheck {x y : Tape} {n : Nat} (h : ∀i<n,x i=y i) :
    ∀i<n+1,check x i=check y i := by
  have t := Zero.Cycle.undo h (digits "21212121")
  have e := Zero.Cycle.undo (Flip.Reset.joinLocal t (Nat.testBit 0x2b8) 11) (output 0).past
  exact fun i hi => Flip.Reset.joinLocal e (output 0).word.testBit 24 i (by omega)

def finite : Nat → Tape
  | 0 => fun _ => false
  | i+1 => check (finite i)

def stock : Tape := fun i => finite (i+1) i

theorem stable (d m i : Nat) (l : i<d) (h : d≤m) : finite d i=finite m i := by
  induction d generalizing m i with
  | zero => omega
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m => exact localCheck (n:=d) (fun r hr => ih _ _ hr (by omega)) _ l

theorem expose : stock=check stock := by
  funext i
  change finite (i+1) i=_
  exact localCheck (n:=i) (fun r hr => (stable (r+1) i r (by omega) hr).symm) i (by omega)

def plan : Nat → Tape
  | 0 => stock
  | j+1 => hold true (plan j)

def warm (b : Bool) : Nat → State
  | 0 => init b
  | i+1 => turn true (warm b i)

def steady (b : Bool) : Nat → State
  | 0 => init b
  | i+1 => next (steady b i)

def value (b : Bool) (m : Nat) : Nat → State
  | 0 => init b
  | i+1 => if i<4*m then turn true (value b m i) else next (value b m i)

theorem warm_ok (b : Bool) (i : Nat) :
    warm b i≠1 ∧ phase (warm b i)=(i%2==0) := by
  induction i with
  | zero => cases b <;> decide
  | succ i ih =>
    have e (a : State) : a≠1 → turn true a≠1 ∧ phase (turn true a)=(!phase a) := by
      decide +revert +kernel
    obtain ⟨a,z⟩ := e _ ih.1
    rw [warm,z,ih.2]
    exact ⟨a,by cases u : i%2 with
      | zero => rw [show (i+1)%2=1 by omega];rfl
      | succ k => rw [show (i+1)%2=0 by omega];rfl⟩

theorem restored (b : Bool) (m : Nat) : warm b (4*m)=init b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,warm,warm,warm,warm,ih]
    cases b <;> rfl

theorem before (b : Bool) (i m : Nat) (l : i≤4*m) : value b m i=warm b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [value,if_pos (by omega),ih (by omega),warm]

theorem after (b : Bool) (m i : Nat) : value b m (4*m+i)=steady b i := by
  induction i with
  | zero => exact (before b _ m (Nat.le_refl _)).trans (restored b m)
  | succ i ih => rw [←Nat.add_assoc,value,if_neg (by omega),ih,steady]

theorem steady_ok (b : Bool) (i : Nat) :
    steady b i=(if b then 2 else if i%2=0 then 3 else 0) := by
  induction i with
  | zero => cases b <;> rfl
  | succ i ih =>
    rw [steady,ih]
    cases b
    · by_cases l : i%2=0
      · rw [if_pos l,if_neg (by omega : (i+1)%2≠0)];rfl
      rw [if_neg l,if_pos (by omega : (i+1)%2=0)];rfl
    rfl

theorem phase_ok (b : Bool) (m i : Nat) :
    phase (value b m i)=((i%2==0) || (b && decide (4*m<i))) := by
  by_cases l : i≤4*m
  · rw [before _ _ _ l,(warm_ok _ _).2,decide_eq_false (by omega)]
    simp
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4*m≤i)
  rw [after,steady_ok,decide_eq_true (by omega),show (4*m+r)%2=r%2 by omega]
  cases b
  · by_cases a : r%2=0
    · rw [if_pos a,a];rfl
    rw [if_neg a,beq_eq_false_iff_ne.mpr a];rfl
  simp; rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
