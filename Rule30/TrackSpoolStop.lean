import Rule30.TrackSpoolOrbit

/-! The fixed-site alarm and complete sampled tapes coexist on the
same orbit. This alarm is a parallel consequence of the first
letter choice. Its timing is independent of subsequent Y repairs. -/
namespace Rule30.TrackSpool.Window
open DoubleRelay.Bobbin Frame
set_option Elab.async false
set_option maxRecDepth 4000

theorem sourceHalt (cmd : Option Bool) :
    Halts CTS.next CTS.halted (program cmd) ↔ cmd≠some true := by
  cases cmd with
  | none =>
    constructor
    · intro _;decide
    intro _
    rw [Code.boundary]
    exact ⟨2,rfl⟩
  | some b =>
    change Halts CTS.next CTS.halted (program (some b)) ↔ some b≠some true
    have e : program (some b)=Choice.input 0 b := by cases b <;> rfl
    rw [e,Choice.halt]
    cases b <;> decide

theorem exhausted (z : Int) :
    (sample (input z none) z 1 false).tape=[] ∧
    (sample (input z (some false)) z 2 false).tape=[] ∧
    Code.elapsed (program none) 2=20 ∧ Code.elapsed (program (some false)) 4=60 := by
  rw [orbit z none 1 false (Nat.le_refl 2),orbit z (some false) 2 false (Nat.le_refl 4)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem positive (z : Int) (k : Nat) (y : Bool) :
    (sample (input z (some true)) z k y).tape.length=(if y then 48 else 16)*2^k := by
  rw [orbit z (some true) k y trivial]
  exact count _ _

theorem launch (z : Int) {cmd : Option Bool} (off : cmd≠some true) :
    Loop.Prefix (Pulse.atSite (input z cmd) z) := by
  intro i l
  rw [show Pulse.atSite (input z cmd) z i=Pulse.atSite (Pulse.input z false) z i from by
    rw [Pulse.atSite,Pulse.atSite,input,start,Pulse.input,if_neg (show z+i≠z+2 by omega),
      if_neg (show z+i≠z+2 by omega)]
    have h : high (frame cmd)=false := by
      cases cmd with
      | none => rfl
      | some b => cases b <;> first | rfl | contradiction
    rw [h]]
  exact Pulse.launch z i l

theorem first (d : Nat) {cmd : Option Bool} (off : cmd≠some true) :
    Pulse.reports (input (d+2) cmd) (3*d) :=
  Pulse.first (launch _ off)

theorem silent (z : Int) (t : Nat) :
    ¬Pulse.hit (run (input z (some true)) t) := by
  change ¬Pulse.hit (run (start z grow) t)
  rw [live]
  exact Pulse.quiet _ _ _

theorem halt (cmd : Option Bool) :
    (∃ t,Pulse.hit (run (input 252 cmd) t)) ↔ Halts CTS.next CTS.halted (program cmd) := by
  rw [sourceHalt]
  constructor
  · rintro ⟨t,h⟩ rfl
    exact silent _ _ h
  intro off
  exact ⟨750,(first 250 off).1⟩

theorem simultaneous (cmd : Option Bool) :
    (∀ k y,through cmd (2*k+y.toNat) →
      sample (input 252 cmd) 252 k y=Code.epoch (program cmd) (2*k+y.toNat)) ∧
    ((∃ t,Pulse.hit (run (input 252 cmd) t)) ↔ Halts CTS.next CTS.halted (program cmd)) ∧
    (cmd≠some true → Pulse.reports (input 252 cmd) 750) :=
  ⟨orbit 252 cmd,halt cmd,first 250⟩

end Rule30.TrackSpool.Window
