import Rule30.DoubleTapePentRewriteStream

/-!
For an arbitrary sequence of reversible bit transfers, one change to
a rewritten command flips every later rewritten command. In particular
the physical write distances can diverge along a single trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
set_option Elab.async false

def forwards (p : Program) := ∀ i b, active ((p i).output b)=b

def date (p : Program) (i : Nat) := clock p i+(p i).date
def changed (p : Program) (q : Bool) (i : Nat) :=
  (p i).change (run (input p q) (clock p i))

variable {p : Program} {i j : Nat}

theorem clock_next (p : Program) (i : Nat) :
    clock p (i+1)=clock p i+(p i).period := rfl

theorem first (p : Program) (i : Nat) : date p i<clock p (i+1) := by
  rw [date,clock_next]
  unfold Pass.period Pass.date
  omega

theorem later (p : Program) (e : i<j) : date p i<clock p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|l
    · exact first _ _
    rw [clock_next]
    exact Nat.lt_of_lt_of_le (ih l) (Nat.le_add_right _ _)

theorem one (p : Program) (q : Bool) (i : Nat) (j : Int) :
    changed p q i j≠run (input p q) (date p i) j ↔ j=(p i).site := by
  rw [date,run_add]
  exact Pass.one _ _ _

theorem forwards.step (a : forwards p) (q : Bool) (i : Nat) :
    state p q (i+1)=((p i).digit ^^ state p q i) :=
  a i _

theorem forwards.switched (a : forwards p) (q : Bool) (l : i<j) :
    Ready p j (run (changed p q i) (clock p j-date p i)) (!(state p q j)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [clock_next,a.step]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|e
    · subst j
      have g := (execute p q i).switched
      rw [a i] at g
      rw [date,Nat.add_sub_add_left]
      exact g
    have g := (ih e).step
    rw [Pass.next,a j,Bool.xor_not] at g
    rw [show clock p j+(p j).period-date p i=clock p j-date p i+(p j).period by
      have := later p e;omega,run_add]
    exact g

theorem forwards.command (a : forwards p) (q : Bool) (l : i<j) :
    run (changed p q i) (date p j-date p i) (p j).site=
      (!(run (input p q) (date p j) (p j).site)) := by
  have r := (a.switched q l).trace.pin
  rw [←run_add,show clock p j-date p i+(p j).date=date p j-date p i by
    have := later p l;unfold date at *;omega,Bool.xor_not] at r
  rw [r,show run (input p q) (date p j) (p j).site=_ from command_bit p q j]

def chain (k : Nat → Nat) (d : Nat → Bool) : Program := fun i => toggle (k i) (d i)

theorem full (k : Nat → Nat) (d : Nat → Bool) : forwards (chain k d) := by
  intro i b
  rw [chain,toggled,active_phase]

theorem reaching (d : Nat → Bool) (q : Bool) (l : i<j) :
    let p := chain id d
    run (changed p q i) (date p j-date p i) (-3-↑j)=
      (!(run (input p q) (date p j) (-3-↑j))) :=
  (full id d).command q l

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
