import Rule30.CompassBellCrestTempoFieldCarryRecurTagForm

/-! Third and later passes give two consecutive tag heads per
physical job. This includes all infinitely many jobs after the last
input operand and every future generated symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

def menu (w : Word) (k : Nat) := head (w.drop k)
def current (w : Word) := state (menu w) false
def date (w : Word) : Nat → Nat
  | 0 => begin w
  | k+1 => date w k+(piece (menu w k)).length

theorem nextTail (w : Word) (k : Nat) : w.drop (k+1)=(w.drop k).tail := by
  rw [←List.drop_drop]
  cases w.drop k <;> rfl

theorem fresh (w : Word) (k : Nat) (l : w.length≤k) : menu w k=false := by
  rw [menu,List.drop_eq_nil_of_le l]
  rfl

theorem range (b : Bool) : 16≤(piece b).length ∧ (piece b).length≤32 := by
  cases b <;> decide

theorem after (w : Word) (k : Nat) :
    Form (go (start w) (date w k)) (current w k) (w.drop k) := by
  induction k with
  | zero =>
    rw [List.drop_zero]
    exact startForm w
  | succ k ih =>
    rw [date,plus,nextTail]
    exact ih.next

theorem heads (w : Word) (k : Nat) :
    ∃v,go (start w) (date w k)=cfg (phase (current w k)) (block (current w k) (menu w k)++v) :=
  (after w k).pair

theorem nextStep (w : Word) (i : Nat) : go (start w) (i+1)=CTS.next (go (start w) i) := by
  rw [plus];rfl

theorem consecutive (w : Word) (k : Nat) :
    let x := go (start w) (date w k)
    let y := go (start w) (date w k+1)
    x.phase.val=phase (current w k) ∧ x.tape.head?=some (current w k) ∧
    y.phase.val=phase (current w k)+1 ∧ y.tape.head?=some (menu w k) := by
  obtain ⟨v,h⟩ := heads w k
  dsimp only
  rw [nextStep,h,block]
  change _ ∧ _ ∧ (CTS.next (cfg _ (_::_::_))).phase.val=_ ∧ _
  rw [pop,List.cons_append]
  cases current w k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem bounds (w : Word) (k : Nat) :
    date w k+16≤date w (k+1) ∧ date w (k+1)≤date w k+32 := by
  rw [date]
  have := range (menu w k)
  omega

theorem growing (w : Word) {k j : Nat} (l : k<j) : date w k+16≤date w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have q := bounds w j
    by_cases m : k<j
    · have := ih m;omega
    rw [show k=j by omega]
    exact q.1

theorem window (w : Word) (i : Nat) (l : begin w≤i) :
    ∃k,date w k≤i ∧ i<date w (k+1) := by
  induction i with
  | zero => unfold begin first at l;omega
  | succ i ih =>
    by_cases a : begin w≤i
    · obtain ⟨k,b,c⟩ := ih a
      by_cases g : i+1<date w (k+1)
      · exact ⟨k,by omega,g⟩
      exact ⟨k+1,by omega,by have := bounds w (k+1);omega⟩
    have z : date w 0=begin w := rfl
    exact ⟨0,by omega,by have := bounds w 0;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
