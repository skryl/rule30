import Rule30.DoubleRelayDuetRun

/-!
Read the source through the same three stationary packet pins
as Ring, including the two opening writes and every crossing.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
set_option Elab.async false

variable (s : Supply) (f : Renew.Route) (z : Bits)

theorem pins (n : Nat) :
    let x := row s f z
    let q := result s f z n
    Ring.raw x n=Serial.symbol q ∧ Ring.live x n=decide (q≠0) ∧ Ring.high x n=decide (q=2) := by
  have a := arrived s f z n
  let t := Ring.packet n
  let q := result s f z n
  have read (j : Nat) (l : j<8) :
      run (row s f z) t (0+(j:Int)+ -410)=(Two.Feedback.Five.packet (encode q)).testBit j :=
    (a.data j l).symm
  have e (v : State) :
      let w := Two.Feedback.Five.packet (encode v)
      w.testBit 7=Serial.symbol v ∧ ((!w.testBit 3) || w.testBit 2)=decide (v≠0) ∧
        (w.testBit 7 && (!w.testBit 2))=decide (v=2) := by decide +revert +kernel
  have a₂ : run (row s f z) (Ring.packet n) (-408)=_ := read 2 (by decide)
  have a₃ : run (row s f z) (Ring.packet n) (-407)=_ := read 3 (by decide)
  have a₇ : run (row s f z) (Ring.packet n) (-403)=_ := read 7 (by decide)
  simp only [Ring.raw,Ring.live,Ring.high,a₂,a₃,a₇]
  exact e _

theorem same (n : Nat) :
    let x := row s f z
    let y := input s f z
    Ring.raw x n=Admission.raw y n ∧ Ring.live x n=KillPin.live y n ∧ Ring.high x n=KillPin.high y n := by
  obtain ⟨a,b,c⟩ := pins s f z n
  obtain ⟨l,u⟩ := measured s f z n
  exact ⟨a.trans (KillPin.written s f z n).raw.symm,b.trans l.symm,c.trans u.symm⟩

theorem faithful (k p : Nat) (l : p<phases s.later) :
    (Renew.source s f z (phases s.later*k+p)).tape.head?=
      Ring.sourceRead s (row s f z) k p := by
  have a (n : Nat) := (same s f z n).1
  have b (n : Nat) := (same s f z n).2.1
  have c (n : Nat) := (same s f z n).2.2
  rw [KillPin.faithful _ _ _ _ _ l]
  simp only [Ring.sourceRead,KillPin.sourceRead,Ring.head,KillPin.head,older,a,b,c]

theorem earlyRead (k i : Nat) (u : 0<i) (l : i<turns s.later) :
    run (row s f z) (Ring.written (index s k i)) (-301)=
      Admission.raw (input s f z) (index s k i) :=
  (early s f z k i u l).raw.trans (KillPin.written s f z _).raw.symm

variable {f z} {k : Nat} {y : Bits}

theorem generated (e : Renew.spin f z k=some y) :
    Ring.writes s (row s f z) k=y := by
  obtain ⟨_,_,a,_,_,b⟩ := KillPin.front s e
  rw [Ring.writes,earlyRead _ _ _ _ _ (by decide) (by unfold turns;omega),
    earlyRead _ _ _ _ _ (by decide) (by unfold turns;omega),Fresh.firstPin a,Fresh.firstPin b]
  rfl

theorem crossed (e : Renew.spin f z k=some y) (j : Nat) (l : j<s.later.length) :
    let x := row s f z
    let n := cross s k j
    Ring.raw x (n 0)=y.1 ∧ Ring.raw x (n 1)=(y.1 ^^ bit (old s k) j) ∧
      Ring.raw x (n 2)=y.1 ∧ Ring.raw x (n 3)=y.2 := by
  obtain ⟨a,b,c,d,_⟩ := KillPin.crossed s e j l
  have g (i : Nat) := (same s f z i).1
  simp only [g,Fresh.firstPin a,Fresh.firstPin b,Fresh.firstPin c,Fresh.firstPin d]
  simp [invert,swap,Bool.xor_comm]

theorem reused (e : Renew.spin f z k=some y) :
    let x := row s f z
    (Ring.raw x (reuse s k 0),Ring.raw x (reuse s k 1))=Ring.writes s x k := by
  obtain ⟨a,b⟩ := used s e
  dsimp only
  rw [generated s e,(same _ _ _ _).1,(same _ _ _ _).1,Fresh.firstPin a,Fresh.firstPin b]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
