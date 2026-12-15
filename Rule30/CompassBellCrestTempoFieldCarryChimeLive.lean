import Rule30.CompassBellCrestTempoFieldCarryChimeCycle

/-! Both generated commands occur on the literal tag tape at the
computed dates. The state comes from the Queue return. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

def menu (w : Word) (k : Nat) := head (w.drop k) (k-w.length)
def current (w : Word) := Recur.state (menu w) false
def lengthAt (w : Word) (k : Nat) := span (w.drop k) (k-w.length)
def date (w : Word) : Nat → Nat
  | 0 => begin w
  | k+1 => date w k+lengthAt w k

theorem tailMenu (w : Word) (k : Nat) (l : w.length≤k) : menu w k=tick (k-w.length) := by
  rw [menu,List.drop_eq_nil_of_le l]
  rfl

theorem earlyMenu (w : Word) (k : Nat) (l : k<w.length) : menu w k=Tag.menu w k := by
  rw [menu,Tag.menu,head,Tag.head,List.head?_drop,List.getElem?_eq_getElem l]
  rfl

theorem lane (w : Word) (k : Nat) (h : menu w k=true) : (k-w.length)%3=0 := by
  by_cases l : w.length≤k
  · rw [tailMenu w k l,tick,decide_eq_true_eq] at h
    exact h
  omega

theorem sceneNext (a : Bool) (w : Word) (k : Nat) :
    go (scene a (w.drop k) (k-w.length)) (lengthAt w k)=
      scene (Recur.result a (menu w k)) (w.drop (k+1)) (k+1-w.length) := by
  rw [Tag.nextTail,menu,lengthAt]
  by_cases l : w.length≤k
  · rw [List.drop_eq_nil_of_le l,show k+1-w.length=k-w.length+1 by omega]
    exact branchStep a _
  rw [show k-w.length=0 by omega,show k+1-w.length=0 by omega,sceneZero,sceneZero]
  have p : (w.drop k).length=w.length-k := List.length_drop
  cases e : w.drop k with
  | nil => rw [e,List.length_nil] at p;omega
  | cons b u => exact neutral a b u

theorem after (w : Word) (k : Nat) :
    go (start w) (date w k)=scene (current w k) (w.drop k) (k-w.length) := by
  induction k with
  | zero =>
    rw [date,(written w).1,List.drop_zero,Nat.zero_sub,sceneZero]
    rfl
  | succ k ih =>
    rw [date,plus,ih,sceneNext]
    rfl

theorem heads (w : Word) (k : Nat) :
    ∃v,go (start w) (date w k)=cfg (basePhase (current w k) (k-w.length))
        (bar (current w k) (menu w k) (lengthAt w k)++v) := by
  rw [after]
  exact sceneHeads _ _ _ (fun h => Nat.sub_eq_zero_of_le
    (Nat.le_of_not_gt (fun l => h (List.drop_eq_nil_of_le (by omega)))))

theorem bounds (w : Word) (k : Nat) :
    12≤lengthAt w k ∧ lengthAt w k≤34 := limits _ _

theorem grows (w : Word) (k : Nat) :
    date w k+12≤date w (k+1) ∧ date w (k+1)≤date w k+34 := by
  rw [date]
  have := bounds w k
  omega

theorem window (w : Word) (i : Nat) (l : begin w≤i) :
    ∃k,date w k≤i ∧ i<date w (k+1) := by
  induction i with
  | zero => unfold begin Tag.first at l;omega
  | succ i ih =>
    by_cases a : begin w≤i
    · obtain ⟨k,b,c⟩ := ih a
      by_cases g : i+1<date w (k+1)
      · exact ⟨k,by omega,g⟩
      exact ⟨k+1,by omega,by have := grows w (k+1);omega⟩
    have z : date w 0=begin w := rfl
    exact ⟨0,by omega,by have := grows w 0;omega⟩

theorem nextStep (w : Word) (i : Nat) : go (start w) (i+1)=CTS.next (go (start w) i) := by
  rw [plus];rfl

theorem phaseBound (a : Bool) (j : Nat) : basePhase a j+1<32 ∧ basePhase a j≠25 := by
  cases a <;> simp [basePhase,Tag.phase,bias] <;> omega

theorem consecutive (w : Word) (k : Nat) :
    let x := go (start w) (date w k)
    let y := go (start w) (date w k+1)
    let p := basePhase (current w k) (k-w.length)
    x.phase.val=p ∧ x.tape.head?=some (current w k) ∧
    y.phase.val=p+1 ∧ y.tape.head?=some (menu w k) := by
  obtain ⟨v,h⟩ := heads w k
  dsimp only
  rw [nextStep,h,bar]
  change _ ∧ _ ∧ (CTS.next (cfg _ (_::_::_))).phase.val=_ ∧ (CTS.next (cfg _ (_::_::_))).tape.head?=_
  rw [pop,List.cons_append]
  have q := phaseBound (current w k) (k-w.length)
  exact ⟨Nat.mod_eq_of_lt (by omega),rfl,Nat.mod_eq_of_lt q.1,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
