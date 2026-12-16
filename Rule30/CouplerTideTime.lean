import Rule30.CouplerTideMove

/-! Every ordinary 01 pair has really written its zero on
both orbits before either delivery. The quiet source has just
begun regenerating the productive pair. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false


variable (n : Nat) (empty b : Bool)

theorem finiteTimes :
    base n true+units n true (high n)=13*2^high n ∧
    base n true+units n true (last n)=28*2^high n ∧
    base n true+units n true (finish n)=40*2^high n := by
  rw [age n true (high n) (by unfold finish;omega),
    age n true (last n) (by unfold finish last;omega),
    age n true (finish n) (by simp),(generated n).1,(finite n).2.1,(finite n).2.2]
  change 2^high n*13=_ ∧ 2^(high n+2)*7=_ ∧ 2^(high n+3)*5=_
  rw [Nat.pow_add,Nat.pow_add]
  omega

theorem quietTimes :
    base n false+units n false (high n+1)=26*2^high n ∧
    base n false+units n false (last n)=92*2^high n := by
  rw [age n false (high n+1) (by simp),age n false (last n) (by simp),
    (initialPair n).1,(initialPair n).2]
  change 2^(high n+1)*13=_ ∧ 2^(high n+2)*23=_
  rw [Nat.pow_add,Nat.pow_add]
  omega

theorem crossing :
    atTick n false (high n+1)<date n empty ∧ date n empty<atTick n false (last n) := by
  have f := finiteTimes n
  have q := quietTimes n
  have a := ages n
  have d := Nat.two_pow_pos (offset n)
  have bound : 2^offset n≤2^high n*2 := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold offset high;omega)
  have p := Nat.two_pow_pos (high n)
  rw [←actual,atTick,atTick,atTick]
  cases empty
  · rw [show rank n false=last n from rfl]
    constructor <;> apply Nat.mul_lt_mul_of_pos_left _ (by decide) <;> omega
  rw [show rank n true=finish n from rfl]
  constructor <;> apply Nat.mul_lt_mul_of_pos_left _ (by decide) <;> omega

theorem previous :
    atTick n b (4*n+1)<date n empty ∧ atTick n b (high n+1)<date n empty := by
  have q : atTick n b (high n+1)<date n empty := by
    cases b
    · exact (crossing n empty).1
    rw [←actual]
    exact compare n true _ _ (fun _ => (enough n empty).2)
      (by unfold rank last finish;split <;> omega)
  exact ⟨Nat.lt_trans (compare n b _ _ (by unfold finish;omega)
    (by unfold high;omega)) q,q⟩

theorem writes (i : Nat) (l : i<2*n) :
    ∃ w, source n b (2*i+1)=head1 (true::w) ∧
      source n b (2*i+2)=head0 (w++[false]) ∧
      Binary.parse (clock n empty b) 3
        (Ruler.frame (board n empty b) (atTick n b (2*i+2))) (2*i+2) (w++[false])=true ∧
      atTick n b (2*i+2)<date n empty := by
  obtain ⟨w,_,p,r⟩ := slot n b i l
  refine ⟨w,p,r,?_,Nat.lt_trans (compare n b _ _ (by unfold finish high;omega)
    (by omega)) (previous n empty b).1⟩
  rw [unique _ _ _ _ _ _ (by unfold finish high;omega),r]
  exact ⟨rfl,rfl⟩

theorem emptied : atTick n true (finish n)<date n empty+Dispatch.delay (date n empty) := by
  have f := finiteTimes n
  have p := Nat.two_pow_pos (high n)
  unfold Dispatch.delay
  rw [←actual,atTick,atTick]
  cases empty
  · rw [show rank n false=last n from rfl]
    omega
  rw [show rank n true=finish n from rfl]
  omega

end Rule30.Coupler.Tide
