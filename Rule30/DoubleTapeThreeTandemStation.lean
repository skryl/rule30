import Rule30.DoubleTapeThreeTandemCarry

/-!
One fixed stationary detector for the second terminal borrow.
Reporting dates are chosen independently of the operand and both
flags. The initial requests for one or two debits differ at one site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bank
open Two.Feedback
open Five.PairLatch (value)
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false

def mark (n : Nat) : Report.Flags := fun i => decide (i=n)
def alarm := Safe.alarm 19

theorem hit (w : Bank) (q : State) (i : Nat) :
    w.state q (i+1)=0 ↔
      q≠1 ∧ value (w.lower (i+1))=(initialB q).toNat := by
  rw [w.control]
  have e := w.distinct q i
  have a : w.C q (i+1)=true ↔ q≠1 ∧ value (w.lower (i+1))=(initialB q).toNat := by
    simp [(w.flags q i).2,initialC]
  rw [←a]
  revert e
  cases w.B q (i+1) <;> cases w.C q (i+1) <;> decide

theorem exact_time (w : Bank) (r : Report.Flags) (q : State) (t : Nat) (h : r 0=false) :
    alarm.fires (run (w.input r q) t) ↔
      ∃ i, t=14646*(i+1) ∧ r (i+1)=true ∧
        q≠1 ∧ value (w.lower (i+1))=(initialB q).toNat := by
  rw [alarm,input,show 19=3*6+1 by decide,Report.exact_time w.fits]
  constructor
  · rintro ⟨k,eq,a,b⟩
    cases k with
    | zero => rw [h] at a;cases a
    | succ i =>
      rw [w.clock] at eq
      exact ⟨i,eq,a,(w.hit q i).mp b⟩
  rintro ⟨i,e,a,b⟩
  rw [←w.clock] at e
  exact ⟨i+1,e,a,(w.hit q i).mpr b⟩

theorem once (w : Bank) (q : State) (n t : Nat) :
    alarm.fires (run (w.input (mark (n+1)) q) t) ↔
      t=14646*(n+1) ∧ q≠1 ∧ value (w.lower (n+1))=(initialB q).toNat := by
  rw [w.exact_time _ _ _ (by simp [mark])]
  simp [mark]
  constructor
  · rintro ⟨i,a,rfl,b⟩
    exact ⟨a,b⟩
  rintro ⟨a,b⟩
  exact ⟨n,a,rfl,b⟩

theorem one_pin (w : Bank) (r : Report.Flags) (j : Int) :
    w.input r 0 j≠w.input r 2 j ↔ j= -2 := by
  simp only [input,Report.input,Cycle.input,Three.select]
  by_cases e : j= -2
  · subst j
    simp
  by_cases lo : j< -2
  · simp [lo,e]
  rw [if_neg lo,if_neg lo,if_neg e,if_neg e]
  have a : decide ((0:State)≠1)=decide ((2:State)≠1) := rfl
  have b : decide ((0:State)=1)=decide ((2:State)=1) := rfl
  rw [a,b]
  simp [e]

theorem periodic (w : Bank) (n a d : Nat) (pos : 0<d)
    (e : ∀ i, a≤i → w.bits (i+d)=w.bits i) (q : State) :
    eventuallyRepeats (w.input (mark n) q) := by
  apply Report.periodic _ _ _ _ (a+n+1) d pos
  · intro i hi
    simp [script,block,e i (by omega),show i+d≠0 by omega,show i≠0 by omega]
  intro i hi
  simp [mark,show i+d≠n by omega,show i≠n by omega]

theorem handoff (w : Bank) (q : State) (r : Report.Flags) (i : Nat) :
    let x := w.input r q
    let j := (w.bits i).length
    let a := attend (row x i) j
    let b := attend (row x (i+1)) 0
    b 3=a 3 ∧ b 7=a 7 := by
  have h := Report.start 6 w.script r q
  have u := (trace h i).result
  have v := (trace h (i+1)).initial
  have a := w.entry q i
  have b := w.entry q (i+1)
  dsimp only
  rw [input,v.1,v.2,b.1,b.2]
  rw [show w.bits i=(w.block i).bits by rfl,u.1,u.2]
  rw [left,right,intermediate,a.1,a.2]
  simp only [B,C,lower,Five.Tandem.subtract_append,Five.Tandem.terminal_append]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bank
