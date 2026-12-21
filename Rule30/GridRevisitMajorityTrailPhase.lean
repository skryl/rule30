import Rule30.GridRevisitMajorityTrailSelect
import Rule30.RingClock
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

/-!
The first new ray after a dyadic delay flips at that delay on every later tick. All previously reached rays have already repeated.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Phase

theorem front (t : Nat) :
    steps spike t (2*t)=true ∧ ∀i,2*t<i → steps spike t i=false := by
  induction t with
  | zero =>
    constructor
    · rfl
    intro i hi
    simp [steps,spike,show i≠0 by omega]
  | succ t ih =>
    rw [Nat.mul_succ,steps]
    constructor
    · rw [push,ih.1,ih.2 _ (by omega)]
      simp
    intro i hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm,push,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

def due (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let j := due t n
           if steps spike t j≠spike j then j else n+1

theorem due_ok (t d : Nat) :
    due t d≤d ∧ (∀i<due t d,steps spike t i=spike i) ∧
    (steps spike t (due t d)=spike (due t d) → ∀i≤d,steps spike t i=spike i) := by
  induction d with
  | zero =>
    rw [due]
    exact ⟨Nat.le_refl 0,by omega,fun e i l=> by rwa [show i=0 by omega]⟩
  | succ d ih =>
    rw [due]
    by_cases e : steps spike t (due t d)=spike (due t d)
    · simp only [e,ne_eq,not_true_eq_false,if_false]
      refine ⟨Nat.le_refl _,fun i h=>ih.2.2 e i (by omega),?_⟩
      intro p i l
      by_cases a : i=d+1
      · rwa [a]
      exact ih.2.2 e i (by omega)
    rw [if_pos e]
    exact ⟨by omega,ih.2.1,fun q=>False.elim (e q)⟩

def pin (k : Nat) := due (2^k) (2*2^k)

theorem bound (k : Nat) : pin k≤2*2^k := (due_ok _ _).1

theorem new (k : Nat) : steps spike (2^k) (pin k)≠spike (pin k) := by
  intro e
  have h := (due_ok _ _).2.2 e _ (Nat.le_refl _)
  rw [(front _).1] at h
  have hp : 0<2^k := Nat.pow_pos (by decide)
  simp [spike,show 2*2^k≠0 by omega] at h

theorem cycle (k t : Nat) : ∀i<pin k,steps spike (t+2^k) i=steps spike t i := by
  rw [Nat.add_comm,steps_add]
  exact Machine.Fixed.tickSame (due_ok _ _).2.1 t

theorem delta {x y : Tape} {j : Nat} (h : ∀i<j,x i=y i) (d : x j= !y j) :
    push x j= !push y j := by
  have b : ∀a c : Bool, ((!a) ^^ c)=(!(a ^^ c)) := by decide
  match j with
  | 0 => exact d
  | 1 => rw [push,push,d,h 0 (by decide),b]
  | j+2 => rw [push,push,d,h j (by omega),h (j+1) (by omega),b]

theorem flip (k t : Nat) : steps spike (t+2^k) (pin k)= !steps spike t (pin k) := by
  induction t with
  | zero =>
    rw [Nat.zero_add,steps]
    exact (by decide : ∀a b : Bool,a≠b → a= !b) _ _ (new k)
  | succ t ih =>
    rw [show t+1+2^k=t+2^k+1 by omega,steps,steps]
    exact delta (cycle k t) ih

theorem inc (k : Nat) : pin k<pin (k+1) := by
  by_cases e : pin (k+1)<pin k
  · exact False.elim (new _ (by
      rw [Nat.pow_succ,Nat.mul_two,cycle k _ _ e]
      simpa [steps] using cycle k 0 _ e))
  by_cases g : pin (k+1)=pin k
  · exact False.elim (new _ (by
      rw [g,Nat.pow_succ,Nat.mul_two,flip,Bool.not_eq_eq_eq_not]
      simpa [steps] using flip k 0))
  omega

end Trail.Phase

end Rule30.Grid.Revisit.Majority
