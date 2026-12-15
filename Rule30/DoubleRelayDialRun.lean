import Rule30.DoubleRelayDial
import Rule30.DoubleRelayFreshReach

/-! Synchronized clock arithmetic for all cycles, and the independent
ordinary tag execution. Both choices are absent from the program. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (z : Bits)

def atTurn (s : Supply) (k p : Nat) := phases s.later*k+p

theorem pos : 0<phases s.later := by unfold phases;omega

theorem turn (k p : Nat) (l : p<phases s.later) :
    atTurn s k p/phases s.later=k ∧ atTurn s k p%phases s.later=p := by
  rw [atTurn,Nat.mul_add_div (pos s),Nat.div_eq_of_lt l,Nat.add_comm (phases s.later*k),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem atStep (k p : Nat) (l : p<phases s.later) :
    state s z (atTurn s k p)=labelOf p (spin z k) ∧
    program s (atTurn s k p)=action (old s k) s.later p := by
  simp only [program,state,(turn s k p l).1,(turn s k p l).2,and_self]

theorem execution : Mealy.Execution (program s) (state s z) := by
  refine ⟨fun _ => nonzero _,?_⟩
  intro i
  let k := i/phases s.later
  let p := i%phases s.later
  have u : p<phases s.later := Nat.mod_lt _ (pos s)
  have e : i=atTurn s k p := (Nat.div_add_mod _ _).symm
  obtain ⟨w,g⟩ := atStep s z k p u
  rw [e,w,g]
  dsimp only [action]
  rw [inverse]
  by_cases a : p+1=phases s.later
  · rw [if_pos a,show atTurn s k p+1=atTurn s (k+1) 0 by
      unfold atTurn;rw [Nat.mul_succ];omega,(atStep s z _ _ (pos s)).1,spin]
  rw [if_neg a,show atTurn s k p+1=atTurn s k (p+1) by unfold atTurn;omega,
    (atStep s z _ _ (by omega)).1]

theorem repeats : Mealy.Repeats (program s) (phases s.later) (phases s.later) := by
  refine ⟨pos s,?_⟩
  intro i l
  have a := Nat.div_pos l (pos s)
  have b := Nat.div_pos (show phases s.later≤i+phases s.later by omega) (pos s)
  simp [program,old,show i/phases s.later≠0 by omega,
    show (i+phases s.later)/phases s.later≠0 by omega]

theorem predicted (i : Nat) :
    (source s z i).tape.head?=some ((program s i).emit (state s z i)) := by
  let k := i/phases s.later
  let p := i%phases s.later
  have u : p<phases s.later := Nat.mod_lt _ (pos s)
  have e : i=atTurn s k p := (Nat.div_add_mod _ _).symm
  obtain ⟨w,g⟩ := atStep s z k p u
  rw [e,w,g,atTurn,reached _ _ _ _ (by omega)]
  dsimp only [here,action]
  rw [inverse]
  exact exactHead _ _ _ (old_length _ _) p u

theorem zero : state s z 0=pack z := by
  simp [state,spin,labelOf,orient]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
