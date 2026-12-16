import Rule30.CopperGuardForkResult

/-!
The physical moving parse at all twelve commands of each
simulated step, including all eleven padding commands. The
duration of every constituent command is fixed by its Move.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue.Binary (State parse Move)
open Queue.Fast (shape)
open Queue.Flare.Focus.Path (live state)
open Watched (alarm)

variable (p : Program) (w : Word)

def Active (j : Nat) :=
  let q := socket p w
  let c := q.sender (input p w true)
  let x := moving p w true j
  let s := current p w true j
  State c s (stamp p w true j) ∧ parse c q.width x j s.tape=true ∧
  ∃ d, 0<d ∧ (∀ m,Move c (shape (program p)) x m ↔ m=d) ∧
    whenAt p w true j+q.period*d=whenAt p w true (j+1) ∧
    State c (CTS.next s) (stamp p w true (j+1))

theorem activeSlot (j : Nat) (e : live (program p) (input p w true) (j+1)) :
    Active p w j := by
  obtain ⟨u,r,_⟩ := reads p w true j (fun i h => e i (by omega))
  exact ⟨u,r,advance p w true j e⟩

theorem block (i : Nat) (e : live p w (i+1)) :
    let k := inner p w i
    current p w true k=lift (state p w i) ∧
    (∀ r<12, Active p w (k+r)) ∧
    current p w true (k+12)=lift (state p w (i+1)) ∧
    whenAt p w true k<whenAt p w true (k+12) ∧
    (∀ t, ¬alarm.fires (run (initial p w true) t)) := by
  have h : inner p w i+12=inner p w (i+1) := by unfold inner;omega
  refine ⟨execute p w i,?_,by rw [h,execute],by rw [h];exact progress p w i e,silent p w⟩
  intro r l
  exact activeSlot p w _ (fun j a => high p w (i+1) e j (by omega))

end Rule30.Copper.GuardFork
