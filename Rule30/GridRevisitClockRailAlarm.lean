import Rule30.GridRevisitClockRailInput

/-!
The fixed alarm follows the disjunction of two adjacent inputs and
its first date depends on their computed conjunction. For every
nonempty input, a one-cell intervention at tick 27 changes the date
by 10695 times the scale. The detector never uses a clock.
-/
namespace Rule30.Grid.Revisit.ClockRail.Trigger
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

def time (k : Nat) (d : Bool) := if d then 42+111180*k else 42+100485*k
def blocks (k : Nat) (d : Bool) := if d then 218*k else 203*k

theorem translated (k t : Nat) (i : Int) :
    Rule30.run (field k) t i=Rule30.run blank (3+t) (i-↑(origin k)+46) := by
  induction t generalizing i with
  | zero =>
    rw [Rule30.run,Nat.add_zero,blank_run,field,
      show ↑(3:Nat)-(i-↑(origin k)+46)=(↑(origin k):Int)-43-i by omega]
  | succ t ih =>
    rw [←Nat.add_assoc,Rule30.run,Rule30.run,step,step,ih,ih,ih,
      show i-1-↑(origin k)+46=i-↑(origin k)+46-1 by omega,
      show i+1-↑(origin k)+46=i-↑(origin k)+46+1 by omega]

theorem never (k t : Nat) : ¬detector.fires (Rule30.run (input k false false) t) := by
  rw [untouched,fires]
  intro h
  apply miss (t:=3+t) (r:=((↑(3+t:Nat)+(origin k:Int)-46)%713).toNat)
  intro u l
  have a := h u l
  rw [translated,blank_run,idle,show ((↑(3+t:Nat)-(-↑u-↑(origin k)+46):Int)%713).toNat%713=
    (((↑(3+t:Nat)+(origin k:Int)-46)%713).toNat+u)%713 by omega] at a
  exact a

variable {a b : Bool} {k : Nat}

theorem change (g : (a || b)=true) (l : 0<k) (d : Bool) :
    First (force k a b d) (time k d-27) := by
  have z : time k d-27=15+date 0 d (blocks k d) := by
    cases d <;> simp [blocks,date,speed,time] <;> omega
  rw [z]
  apply (supply k a b d g).first (by unfold origin;omega)
  cases d <;> simp [blocks,date,speed,origin] <;> omega

theorem start_silent (l : 0<k) (a b : Bool) (t : Nat) (p : t<27) :
    ¬detector.fires (Rule30.run (input k a b) t) := by
  rw [inspect _ (origin k+59) _ (by omega)]
  exact quiet (start k a b 0).2 _ _ (by unfold origin;omega)

theorem live (g : (a || b)=true) (l : 0<k) :
    First (input k a b) (time k (a && b)) := by
  have z := change g l (a && b)
  rw [ordinary,stage] at z
  have e : 27≤time k (a && b) := by unfold time;split <;> omega
  constructor
  · have p := z.1
    rwa [←run_add,Nat.add_sub_of_le e] at p
  intro t p
  by_cases u : t<27
  · exact start_silent l a b t u
  have q := z.2 (t-27) (by omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at q

theorem alarm (a b : Bool) (l : 0<k) :
    detector.eventually (input k a b) ↔ (a || b)=true := by
  constructor
  · rintro ⟨t,h⟩
    cases a <;> cases b <;> first | rfl | exact False.elim (never k _ h)
  intro g
  exact ⟨_,(live g l).1⟩

theorem control (g : (a || b)=true) (l : 0<k) :
    stage k a b (↑(origin k)+18)=(a && b) ∧
    First (input k a b) (time k (a && b)) ∧
    (∀d, First (force k a b d) (time k d-27)) ∧
    time k true=time k false+10695*k :=
  ⟨computed k a b,live g l,change g l,by simp [time]; omega⟩

end Rule30.Grid.Revisit.ClockRail.Trigger
