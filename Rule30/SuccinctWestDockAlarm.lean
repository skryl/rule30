import Rule30.SuccinctWestDockLaunch

/-! A first firing decision with no time or phase test. The block
alone gives the first arrival theorem. A common, operand-independent
prefix prevents *every* later false alarm on the rejected launch.
There is no uniqueness claim about fires after acceptance. -/
namespace Rule30.Succinct.West.Wave.Dock
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] Rule30.run

variable {k : Nat} {x : Row} {u v : Bool}

theorem finalView (h : View x (left k) (seed u v)) :
    View (run x (68608*k)) (-1444) (seed u v) := by
  have a := cruise h k
  rw [show left k+↑(68608*k:Nat)= -1444 by unfold left date;omega] at a
  exact a

theorem quiet (h : View x (left k) (seed u v)) (t : Nat) (l : t<date k) :
    ¬alarm.fires (run x t) := by
  by_cases b : t<68608*k
  · apply prior 1427
    intro i a
    have e : left k+20≤i := by unfold left date;omega
    have q := h.2 (i-(left k+20)).toNat
    rw [show left k+20+↑(i-(left k+20)).toNat=i by omega] at q
    rw [q,Packet.supply,pattern,pattern]
    change Barrier.blue.testBit ((((3:Int)+↑(i-(left k+20)).toNat)%67).toNat)=
      Barrier.blue.testBit (((1427+i)%67).toNat)
    congr 2
    unfold left date at *
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [run_add]
  exact approach (finalView h) r (by unfold date at l;omega)

theorem arrive (h : View x (left k) (seed u v)) :
    run x (date k) 0=(u && v) ∧ (alarm.fires (run x (date k)) ↔ (u && v)=false) := by
  rw [date,run_add]
  exact read (finalView h)

theorem first (k : Nat) (u v : Bool) (e : (u && v)=false) :
    alarm.fires (run (board k u v) (date k)) ∧
    ∀t,t<date k → ¬alarm.fires (run (board k u v) t) :=
  ⟨(arrive (start k u v)).2.mpr e,quiet (start k u v)⟩

theorem pinned (k t : Nat) :
    run (board k true true) (date k+t) 0=true ∧
    ¬alarm.fires (run (board k true true) (date k+t)) := by
  rw [run_add]
  apply muted
  intro i a
  by_cases b : i<0
  · exact lock k i b
  rw [show i=0 by omega,(arrive (start k true true)).1]
  rfl

theorem never (k t : Nat) : ¬alarm.fires (run (board k true true) t) := by
  by_cases b : t<date k
  · exact quiet (start k true true) t b
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  exact (pinned k r).2

theorem nand (k : Nat) (u v : Bool) : alarm.eventually (board k u v) ↔ (u && v)=false := by
  constructor
  · rintro ⟨t,h⟩
    cases u <;> cases v <;> first | rfl | exact False.elim (never k t h)
  exact fun e => ⟨date k,(first k u v e).1⟩

end Rule30.Succinct.West.Wave.Dock
