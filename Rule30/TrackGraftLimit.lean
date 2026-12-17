import Rule30.TrackGraftRun

/-! Two raw controls outside the common-odd-letter hypothesis.
The word 0001 halts silently. The word 00000100 reaches the
nonempty fixed point 01 but gives a false alarm. -/
namespace Rule30.TrackGraft
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 6000

def miss : Data := [(false,false),(false,true)]
def stray : Data := [(false,false),(false,false),(false,true),(false,false)]

theorem missed :
    CTS.halted (iterateSource CTS.next (input miss) 196) ∧
    ¬alarm.eventually (install.row (unpack miss)) := by
  have a := Weave.Machine.reached machine (true,unpack miss) 4
  rw [show Weave.clock machine.compile (true,unpack miss) 4=196 by decide +kernel] at a
  constructor
  · change CTS.halted (iterateSource CTS.next (Weave.start machine.compile (true,unpack miss)) 196)
    rw [a];rfl
  rintro ⟨t,e⟩
  have q := raw_alarm (d:=1) (w:=miss) (p:=(false,true)) rfl t
  rw [install,literal,layout,unpacked,show miss.length.log2=1 by rw [show miss.length=2^1 by decide,Nat.log2_two_pow],q] at e
  exact Bool.false_ne_true e.2.symm

theorem unwanted :
    ¬Halts CTS.next CTS.halted (input stray) ∧
    ∀t,alarm.fires (run (install.row (unpack stray)) t) ↔ t=723 := by
  let s : Weave.State := (true,unpack stray)
  have u (m : Nat) : machine.state s (3+m)=(true,payload) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [←Nat.add_assoc,Weave.Machine.state,ih];rfl
  constructor
  · change ¬Weave.Stops machine.compile s
    rw [Weave.Machine.terminal]
    rintro ⟨k,e⟩
    rcases show k=0 ∨ k=1 ∨ k=2 ∨ 3≤k by omega with r|r|r|r
    · subst k;contradiction
    · subst k;contradiction
    · subst k;contradiction
    rw [show k=3+(k-3) by omega,u] at e
    contradiction
  intro t
  have q := raw_alarm (d:=2) (w:=stray) (p:=(false,false)) rfl t
  rw [install,literal,layout,unpacked,show stray.length.log2=2 by rw [show stray.length=2^2 by decide,Nat.log2_two_pow],q]
  exact and_iff_left rfl

end Rule30.TrackGraft
