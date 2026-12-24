import Rule30.QueueDialPrismPush

/-! After a high deletion the preceding first-visit bit distinguishes
the empty tail. A nonempty tail lies in the upper half of its rear
span, including the right endpoint for a single high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
open Pulse (Word)
open Tint (power)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

theorem bounds (v : Word) (live : v≠[]) :
    body v+2≤2^(3*v.length) ∧ 2^(3*v.length)≤2*body v := by
  induction v with
  | nil => contradiction
  | cons b v ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add _ _ 3,show 2^3=8 from rfl,body]
    by_cases g : v=[]
    · cases b <;> simp [g,body]
    have := ih g
    cases b <;> simp <;> omega

variable (p : CTS.Program) (w : Word)

theorem window (j : Nat) (ge : Bearing.level p w<j) (v : Word) :
    ready p w (release j v) (2^(j+3*v.length)) (decide (v=[])) := by
  have k : ∃i,2^(j+3*v.length)=power p w i := by
    refine ⟨j+3*v.length-(Bearing.level p w+1),?_⟩
    rw [Tint.power,Tint.rank]
    congr 1;omega
  by_cases g : v=[]
  · subst v
    have a := another p w _ k
    simp only [release,body,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
      decide_true,ready,if_true] at a ⊢
    exact ⟨Nat.mul_comm ..,a⟩
  obtain ⟨lo,hi⟩ := bounds v g
  rw [ready,if_neg (by simpa using g)]
  refine ⟨?_,?_,k⟩
  · rw [release,Nat.pow_add _ j]
    exact Nat.mul_le_mul_left _ lo
  rw [release,Nat.pow_add _ j,Nat.mul_left_comm 2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem extended (j : Nat) (ge : Bearing.level p w<j) (v z : Word) (t : Nat) :
    push (Tint.output p w) (release j v) (decide (v=[])) z t ↔
      t=release j (v++z) := by
  rw [pushed _ _ _ _ _ _ (window p w j ge v),release,release,Queue.append,
    Nat.add_right_comm (body v),Nat.mul_add (2^j) (body v+2),Nat.pow_add _ j,←Nat.mul_assoc]

theorem aligned (j : Nat) (ge : Bearing.level p w<j) :
    let s := release j [true]
    s=2^(j+3) ∧ first (Tint.output p w) s s ∧ mirror s s s := by
  intro s
  have h : s=2^(j+3) := by simp [s,release,body,Nat.pow_add]
  have y := window p w j ge [true]
  simp only [List.cons_ne_nil,decide_false,ready,Bool.false_eq_true,if_false,
    List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] at y
  refine ⟨h,(record p w s _ y.2.2 y.1 y.2.1 s).mpr h,?_⟩
  exact (returned _ _ _ (by omega)).mpr (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
