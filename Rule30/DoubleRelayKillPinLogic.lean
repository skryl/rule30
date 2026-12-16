import Rule30.DoubleRelayKillPinChain

/-!
Each of the sixteen two-input Boolean functions can control the
same stationary restart cell. Its two operands are the raw digits
written before any older symbols cross the station. Reversing
either of those writes changes exactly the corresponding operand.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Serial (writeTime)
set_option Elab.async false

abbrev Test := Bits → Bool
def logic (h : Test) (y : Bits) := if h y then some (pick true) else none
def writes (s : Supply) (x : Row) (k : Nat) :=
  (Admission.raw x (index s k 2),Admission.raw x (index s k 5))
def slot (b : Bool) := if b then 5 else 2
def before (s : Supply) (h : Test) (b : Bool) :=
  run (input s (logic h) both) (writeTime (slot b))
def revise (s : Supply) (h : Test) (b : Bool) :=
  splice (input s (logic h) both) (writeTime (slot b))

variable (s : Supply) (h : Test) (b : Bool)

theorem status {z y : Bits} {k : Nat} (e : Renew.spin (logic h) z k=some y) :
    result s (logic h) z (finished s k)=act (h y) := by
  rw [finished,atTime _ _ _ _ _ (positive _),Renew.spin,e,opened]
  change send entry (logic h y)=_
  rw [logic]
  cases h y <;> rfl

theorem computed {z y : Bits} {k : Nat} (e : Renew.spin (logic h) z k=some y) :
    let x := input s (logic h) z
    let v := writes s x k
    let u := time (finished s k)
    v=y ∧ run x u (-303)=h v ∧ run x (u+2) (-301)=h v ∧
      run (toggle (run x u)) 2 (-301)=(!(h v)) := by
  obtain ⟨_,_,a,_,_,c⟩ := front s e
  have p : writes s (input s (logic h) z) k=y := by
    rw [writes,Fresh.firstPin a,Fresh.firstPin c];rfl
  have r := status s h e
  have d := (measured s (logic h) z (finished s k)).2
  rw [r,show decide (act (h y)=2)=h y by cases h y <;> rfl] at d
  dsimp only
  rw [p]
  exact ⟨rfl,(switch r).1,d,(switch r).2.1⟩

theorem positioned :
    result s (logic h) both (slot b)=pending true ∧
      result s (logic h) (removed b) (slot b)=pending false := by
  have a (z : Bits) : result s (logic h) z (slot b)=send (wire s.initial (slot b)) (some z) := by
    have v := atTime s (logic h) z 0 (slot b) (by unfold slot turns;split <;> omega)
    rw [index,Nat.mul_zero,Nat.zero_add] at v
    exact v
  rw [a,a]
  cases b <;> exact ⟨rfl,rfl⟩

theorem moved :
    Flow.Path (command s (logic h)) (slot b) (flip (before s h b))
      (fun i => result s (logic h) (removed b) (slot b+i)) := by
  have g := written s (logic h) both (slot b)
  rw [(positioned _ _ _).1] at g
  apply Flow.Gate.path
  · rw [Nat.add_zero,(positioned _ _ _).2]
    exact g.switch
  exact fun i => recurrence _ _ _ _

theorem rewritten (n : Nat) (l : slot b≤n) :
    Flow.Gate (command s (logic h)) n (revise s h b (writeTime n))
      (result s (logic h) (removed b) n) := by
  have v := moved s h b (n-slot b)
  dsimp only at v
  rw [Nat.add_sub_of_le l] at v
  rw [revise,splice,if_neg (by unfold writeTime;omega),
    show writeTime n-writeTime (slot b)=6566*(n-slot b) by unfold writeTime;omega]
  exact v

theorem olderUnchanged (j : Nat) (l : j<s.later.length) :
    let x := revise s h b
    let n := cross s 0 j
    (x (writeTime (n 0)) (-301) ^^ x (writeTime (n 1)) (-301))=bit s.initial j := by
  have u (i : Nat) :
      revise s h b (writeTime (cross s 0 j i)) (-301)=
        Admission.raw (input s (logic h) (removed b)) (cross s 0 j i) := by
    rw [(rewritten s h b _ (by unfold slot cross index;split <;> omega)).raw]
    exact (written _ _ _ _).raw.symm
  dsimp only
  rw [u,u]
  have e : Renew.spin (logic h) (removed b) 0=some (removed b) := rfl
  exact (crossed s e j l).2.2.2.2

theorem control :
    let x := input s (logic h) both
    let u := time (finished s 0)
    run x u (-303)=h both ∧ revise s h b u (-303)=h (removed b) := by
  have a : Renew.spin (logic h) both 0=some both := rfl
  have c : Renew.spin (logic h) (removed b) 0=some (removed b) := rfl
  have l : slot b≤final s 0 := by unfold slot final marker index resume;split <;> omega
  have g := rewritten s h b (final s 0) l
  have d := recurrence s (logic h) (removed b) (final s 0)
  rw [together,status _ _ c] at d
  have v := (gate g d).1
  rw [revise,splice,if_neg (by unfold writeTime;omega),←run_add] at v
  have t : time (finished s 0)=writeTime (final s 0)+6562 := by
    rw [←together];unfold time writeTime;omega
  refine ⟨(switch (status _ _ a)).1,?_⟩
  rw [revise,splice,t,if_neg (by unfold writeTime;omega),
    show writeTime (final s 0)+6562-writeTime (slot b)=
      writeTime (final s 0)-writeTime (slot b)+6562 by unfold writeTime;omega]
  exact v

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
