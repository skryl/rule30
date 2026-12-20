import Rule30.BobbinRelayRailTwinStageFiveEmitCycle

/-!
Changing a generated operand at any round changes the phase of later
writes indefinitely. The experiment changes just that one physical
cell. The reference orbit and both trials obey the same linear clock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Emit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def selected (a : State) (v : Bool) := (Op.branch v).eval (payload a)
def delay (a : State) := if payload a=3 then 0 else 1

theorem transition (a : State) (j : Nat) (v : Bool) :
    let y := replace (steps (initial a) (time j)) (ray j) v
    Holds (steps y 8) (2+33*(j+1)) (selected (stateAt a j) v) ∧
    drop (steps y 8) (2+33*(j+1)+4)=stock := by
  obtain ⟨h,_,t⟩ := contact a j
  let y := replace (steps (initial a) (time j)) (ray j) v
  have e : Holds y (2+33*j+21) (payload (stateAt a j)) := by
    intro i hi
    have ne : 2+33*j+21+i≠ray j := by unfold ray;omega
    exact (if_neg ne).trans (h i hi)
  have d : drop y (2+33*j+21+5)=branchRest stock := by
    funext i
    change drop (replace _ _ _) _ i=_
    rw [drop,replace,if_neg (by unfold ray;omega)]
    exact congrFun t i
  have b := Five.branch (by omega) e d
  have c : y (2+33*j+21+4)=v := if_pos rfl
  rw [c,show 2+33*j+21+12=2+33*(j+1) by omega,
    show 2+33*j+21+16=2+33*(j+1)+4 by omega] at b
  exact b

theorem trial (a : State) (j : Nat) (v : Bool) (r : Nat) :
    Rule30.run (Rec.trial (row (initial a)) (time j) (site j) v)
      (22*(r+1)) (site (j+1+r))=out (stateAt (selected (stateAt a j) v) r) := by
  obtain ⟨h,d⟩ := transition a j v
  have z := loop (by omega) h d r
  have c := (emit (by omega) z.1 (z.2.trans expose)).2.1
  rw [←steps_add,←steps_add,show 8+(22*r+14)=22*(r+1) by omega,
    show 2+33*(j+1)+33*r+25=ray (j+1+r) by unfold ray;omega] at c
  have u := Rec.placed (initial a) (ray j) (time j) v (time (j+1+r)) (ray (j+1+r))
    (by unfold time;omega)
  rw [show time (j+1+r)-time j=22*(r+1) by unfold time;omega,Rec.edited,
    run_eq _ (time j),run_eq] at u
  exact u.symm.trans c

theorem skip (a : State) (j : Nat) : stateAt a (j+1)=stateAt (next a) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stateAt,ih,stateAt]

theorem everyThree (a : State) (j : Nat) :
    out (stateAt a (j+3))=out (stateAt a j) := by
  induction j generalizing a with
  | zero => decide +revert +kernel
  | succ j ih =>
    rw [show j+1+3=j+3+1 by omega,skip,skip a j]
    exact ih _

theorem oscillator (j : Nat) :
    Rule30.run (row (initial 0)) (time j) (site j)=(j%3==2) := by
  rw [signal]
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases l : 3≤j
    · rw [show j=j-3+3 by omega,everyThree,ih _ (by omega),Nat.add_mod]
      simp
    have t : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases t with rfl|rfl|rfl <;> rfl

theorem reflects (a : State) (v : Bool) (m : Nat) :
    out (stateAt (selected a v) (delay a+3*m))=(!v) := by
  induction m with
  | zero => decide +revert +kernel
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,everyThree,ih]

theorem causal (a : State) (j : Nat) (v : Bool) (m : Nat) :
    let r := delay (stateAt a j)+3*m
    Rule30.run (Rec.trial (row (initial a)) (time j) (site j) v)
      (22*(r+1)) (site (j+1+r))=(!v) := by
  dsimp only
  rw [trial,reflects]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Emit
