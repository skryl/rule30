import Rule30.PentaTollSwiftBootSoloSelect
import Rule30.PentaTollSwiftBootSoloClock

/-! Two local consequences of the finite marker test. The first
control pulse is OR followed by NOR. A low first operand gives
carry and sum on successive turns of the variable-depth queue. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Select
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

theorem Test.firstLamp {insert : Bool} (h : Test insert) (a b c : Bool) :
    let x := row insert a b c
    run x 69881 4=(b || c) ∧ run x 69882 4=(!(b || c)) ∧
      run x 69890 (-3)=(b || c) ∧ run x 69891 (-3)=(!(b || c)) := by
  have e : seen (row insert a b c) 1=(b || c) := by
    rw [(h.trace a b c 1 (by decide)).1]
    cases insert <;> cases b <;> cases c <;> rfl
  have k := direct.pulses a (((pins insert).probe b).body c) 1
  dsimp only at k
  rw [row,Marks.load,Probe.load] at e
  rw [e] at k
  exact k

theorem Test.half (h : Test true) (b c : Bool) :
    let x := row true false b c
    let carry := run x 139423 (-1)
    let bit := run x 208960 (-1)
    carry=(b && c) ∧ bit=(b ^^ c) ∧
      2*carry.toNat+bit.toNat=b.toNat+c.toNat := by
  have e : run (row true false b c) 139423 (-1)=(b && c) := by
    refine (h.trace false b c 2 (by decide)).2.trans ?_
    cases b <;> cases c <;> rfl
  have g : run (row true false b c) 208960 (-1)=(b ^^ c) := by
    refine (h.trace false b c 3 (by decide)).2.trans ?_
    cases b <;> cases c <;> rfl
  exact ⟨e,g,by rw [e,g];cases b <;> cases c <;> rfl⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Select
