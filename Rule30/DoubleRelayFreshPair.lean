import Rule30.DoubleRelayFreshPairTest

/-!
Two fixed sites in space-time realize the four counterfactuals
from every seed. There are no further interventions. Both pin
records and all later payload reports agree with the newly chosen
source pair through any amount of older data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
open Serial (writeTime seenTime)
set_option Elab.async false

def goal (u : Bits) : Schedule := fun k _ => spin u k
def test (s : Supply) (z u : Bits) := choose s z (goal u)
def trial (s : Supply) (z u : Bits) := trace s z (test s z u)

variable (s : Supply) (z u : Bits)

theorem only (k p : Nat) :
    test s z u k p=if k=0 ∧ p=0 then combine z u else (false,false) := by
  cases p with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [test,choose,prior,goal,spin,combine]
  | succ p => simp [test,choose,goal,combine]

theorem active (k i : Nat) :
    on (test s z u k) s.later.length i=true ↔
      k=0 ∧ ((i=1 ∧ z.1≠u.1) ∨ (i=4 ∧ z.2≠u.2)) := by
  by_cases e : k=0
  · subst k
    by_cases a : i=1
    · rw [on,if_pos a,only,if_pos (by simp)]
      simp [a,combine]
    by_cases b : i=4
    · rw [on,if_neg a,if_pos b,only,if_pos (by simp)]
      simp [b,combine]
    rw [on,if_neg a,if_neg b]
    split
    · simp [only,a,b,show i/4-1≠0 by omega]
    simp [a,b]
  simp [on,only,e]

theorem twoEdits (t : Nat) (j : Int) :
    trial s z u (t+1) j≠Rule30.step (trial s z u t) j ↔
      j= -301 ∧ ((t+1=13791 ∧ z.1≠u.1) ∨ (t+1=33489 ∧ z.2≠u.2)) := by
  rw [trial,edits]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,i,_,d,g⟩
    obtain ⟨rfl,v⟩ := (active _ _ _ _ _).mp g
    rcases v with ⟨rfl,a⟩|⟨rfl,a⟩
    · exact .inl ⟨by simpa [date,index,writeTime] using d,a⟩
    exact .inr ⟨by simpa [date,index,writeTime] using d,a⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact ⟨0,1,by unfold turns;omega,by simpa [date,index,writeTime] using a,
      (active _ _ _ _ _).mpr ⟨rfl,.inl ⟨rfl,b⟩⟩⟩
  exact ⟨0,4,by unfold turns;omega,by simpa [date,index,writeTime] using a,
    (active _ _ _ _ _).mpr ⟨rfl,.inr ⟨rfl,b⟩⟩⟩

theorem completed :
    let x := trial s z u
    x 13795 (-301)=u.1 ∧ x 13795 (-304)=z.2 ∧
    x 33493 (-301)=u.2 ∧ x 33493 (-304)=u.1 := by
  obtain ⟨_,a,b⟩ := young s z (test s z u) 0
  have h : pair s z (test s z u) 0 0=u := imposed s z (goal u) 0 0 (by omega)
  rw [h] at a b
  rw [state] at a
  rw [index,Nat.mul_zero,Nat.zero_add] at a b
  exact ⟨congrArg Prod.fst a,congrArg Prod.snd a,congrArg Prod.fst b,congrArg Prod.snd b⟩

private theorem split {a b : Bool} {y : Bits} (v : (a,b)=y) :
    a=y.1 ∧ b=y.2 := by rw [←v];exact ⟨rfl,rfl⟩

theorem fifoReturn (k p : Nat) (l : p≤s.later.length) :
    let y := view s z (test s z u) (held s k p)
    let a := (view s z (test s z u) (reuse s k 0)).1
    let b := (view s z (test s z u) (reuse s k 1)).1
    y=spin u k ∧ (a,b)=y ∧
      (source s u (phases s.later*k+(p+4))).tape=(old s k).drop p++[true,y.1,y.2] ∧
      (source s u (phases s.later*k+(s.later.length+5))).tape=[a,b,true] ∧
      (source s u (phases s.later*k+(s.later.length+8))).tape=payload (a,b) := by
  have h : view s z (test s z u) (held s k p)=spin u k := assignments s z (goal u) k p l
  have v : ((view s z (test s z u) (reuse s k 0)).1,
      (view s z (test s z u) (reuse s k 1)).1)=spin u k := selected s z (goal u) k
  have e : (view s z (test s z u) (reuse s k 0)).1=(spin u k).1 := (split v).1
  have f : (view s z (test s z u) (reuse s k 1)).1=(spin u k).2 := (split v).2
  refine ⟨h,v.trans h.symm,?_,?_,?_⟩
  · rw [reached _ _ _ _ (by unfold phases;omega)]
    exact (delayed (old s k) s.later (spin u k) p l).trans
      (congrArg (fun v : Bits => (old s k).drop p++[true,v.1,v.2]) h.symm)
  · rw [reached _ _ _ _ (by unfold phases;omega),e,f]
    exact (entrance (old s k) s.later (spin u k) 0 (by decide)).1
  rw [reached _ _ _ _ (by unfold phases;omega),e,f]
  exact (transfer (old s k) s.later (spin u k) 0).1.trans (bodyStart _ _)

theorem sameSignal (t : Nat) :
    signal.fires (trial s z u t) ↔ signal.fires (run (input s u) t) :=
  (report s z (goal u) t).trans (Fresh.detect s u t).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
