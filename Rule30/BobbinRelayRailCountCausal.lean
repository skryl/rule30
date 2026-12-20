import Rule30.BobbinRelayRailCountRun

/-!
At the same date as the zero test a second physical site holds the
instruction bit. Changing only this second site controls the entire
next count, including every tick of its bounded unary readout.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Stream
open RingScan Carry Shadow.Control
set_option Elab.async false

def location (j : Nat) : Int := ↑(clock j 0)-↑(width j+28 : Nat)
def trial (f : Program) (j : Nat) (v : Bool) :=
  Rec.trial (row (seed f)) (clock j 0) (location j) v

theorem choice (f : Program) (j : Nat) :
    run (row (seed f)) (clock j 0) (location j)=f j := by
  have h := reached f j
  rw [expose f j] at h
  have e := observe (seed f) (bound j) (8*j+8) (width j+28)
    (by unfold bound width;omega) (by unfold bound;omega)
  rw [passes_add] at e
  simpa only [clock,location,atTime,Cascade.frame,Int.zero_add] using e.trans (choose h).1

theorem only (f : Program) (j : Nat) (v : Bool) (i : Int) :
    trial f j v i≠run (row (seed f)) (clock j 0) i ↔ i=location j ∧ v≠f j := by
  by_cases e : i=location j
  · subst i;simp [trial,Rec.trial,choice]
  simp [trial,Rec.trial,e]

theorem force (f : Program) (j : Nat) (v : Bool) (r : Nat)
    (l : r≤select (value f j) v) :
    run (trial f j v) (clock (j+1) r-clock j 0) (place (j+1) r)=
      (select (value f j) v==r) := by
  have a := fits f j
  have t : r≤j+1 := by unfold select at l;split at l <;> omega
  have p := reached f j
  rw [expose f j] at p
  have g := (forceChoice p v).profile
  rw [show width j+60=width (j+1)-1+1 by unfold width;omega] at g
  have c := marker g r l
  rw [←passes_add] at c
  have e (i : Nat) (hi : i<bound j) :
      Rec.edited (seed f) (width j+28) (clock j 0) v i=
        replace (passes (seed f) (8*j+8)) (width j+28) v i := by
    rw [Rec.edited,clock,replace,replace,observe _ _ _ _ (by unfold bound width;omega) hi]
  have s : width (j+1)-1<bound j := by unfold bound width;omega
  have u := Rec.elapsed (Rec.edited (seed f) (width j+28) (clock j 0) v)
    (bound j) (bound (j+1)) (8*j+8) (8+7*r) (width (j+1)-1)
    (by unfold bound width;omega) (by unfold bound width;omega) s
  rw [show 8*j+8+(8+7*r)=8*(j+1)+8+7*r by omega] at u
  exact (Rec.placed _ _ _ _ _ _ (Nat.le_of_lt u.1)).symm.trans
    (u.2.trans ((Rec.equalPasses e _ _ s).trans c))

theorem gated (f : Program) (j : Nat) (v : Bool) :
    run (trial f j v) (clock (j+1) 0-clock j 0) (place (j+1) 0)=(!v) := by
  rw [force _ _ _ _ (by omega)];cases v <;> simp [select]

theorem essential (f : Program) (j : Nat) :
    run (trial f j (!f j)) (clock (j+1) 0-clock j 0) (place (j+1) 0)≠
      run (row (seed f)) (clock (j+1) 0) (place (j+1) 0) := by
  rw [gated,zeroTest,step]
  cases f j <;> simp [select]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Stream
