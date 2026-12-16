import Rule30.DoubleRelayKillPinRing

/-!
All source heads, both written digits and each later reuse can
be decoded from three stationary sites of the synchronized packet.
On ordinary jobs the writes also occur 221 ticks earlier.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
set_option Elab.async false

def raw (x : Row) (n : Nat) := run x (packet n) (-403)
def live (x : Row) (n : Nat) := (!run x (packet n) (-407)) || run x (packet n) (-408)
def high (x : Row) (n : Nat) := raw x n && (!run x (packet n) (-408))
def head (s : Supply) (x : Row) (k p : Nat) :=
  if p=0 then !raw x (index s k 0) else
  if p<4 then raw x (index s k (p+p/2)) else
  if p<s.later.length+4 then raw x (cross s k (p-4) 0) ^^ raw x (cross s k (p-4) 1) else
  if p=s.later.length+4 then live x (Fresh.held s k s.later.length) else
  if p<s.later.length+7 then raw x (reuse s k (p-(s.later.length+5))) else
  if p=s.later.length+7 then live x (reuse s k 2) else
  high x (marker s k (p-(s.later.length+8)))
def sourceRead (s : Supply) (x : Row) (k p : Nat) :=
  if live x (index s k 0) then some (head s x k p) else none
def writes (s : Supply) (x : Row) (k : Nat) :=
  (run x (written (index s k 2)) (-301),run x (written (index s k 5)) (-301))

variable (s : Supply) (d : Bool) (h : Test) (z : Bits)

theorem pins (n : Nat) :
    let x := row s d h z
    let q := result s (tag d h) z n
    raw x n=Serial.symbol q ∧ live x n=decide (q≠0) ∧ high x n=decide (q=2) := by
  have a := arrived s d h z n
  let t := packet n
  let q := result s (tag d h) z n
  have read (j : Nat) (l : j<8) :
      run (row s d h z) t (0+(j:Int)+ -410)=(Two.Feedback.Five.packet (encode q)).testBit j :=
    (a.data j l).symm
  have e (v : State) :
      let w := Two.Feedback.Five.packet (encode v)
      w.testBit 7=Serial.symbol v ∧ ((!w.testBit 3) || w.testBit 2)=decide (v≠0) ∧
        (w.testBit 7 && (!w.testBit 2))=decide (v=2) := by decide +revert +kernel
  have a₂ : run (row s d h z) (packet n) (-408)=_ := read 2 (by decide)
  have a₃ : run (row s d h z) (packet n) (-407)=_ := read 3 (by decide)
  have a₇ : run (row s d h z) (packet n) (-403)=_ := read 7 (by decide)
  simp only [raw,live,high,a₂,a₃,a₇]
  exact e _

theorem same (n : Nat) :
    let x := row s d h z
    let y := input s (tag d h) z
    raw x n=Admission.raw y n ∧ live x n=KillPin.live y n ∧ high x n=KillPin.high y n := by
  obtain ⟨a,b,c⟩ := pins s d h z n
  obtain ⟨l,u⟩ := measured s (tag d h) z n
  exact ⟨a.trans (KillPin.written s (tag d h) z n).raw.symm,b.trans l.symm,c.trans u.symm⟩

theorem faithful (k p : Nat) (l : p<phases s.later) :
    (Renew.source s (tag d h) z (phases s.later*k+p)).tape.head?=
      sourceRead s (row s d h z) k p := by
  have a (n : Nat) := (same s d h z n).1
  have b (n : Nat) := (same s d h z n).2.1
  have c (n : Nat) := (same s d h z n).2.2
  rw [KillPin.faithful _ _ _ _ _ l]
  simp only [sourceRead,KillPin.sourceRead,head,KillPin.head,older,a,b,c]

theorem earlyRead (k i : Nat) (u : 0<i) (l : i<turns s.later) :
    run (row s d h z) (written (index s k i)) (-301)=
      Admission.raw (input s (tag d h) z) (index s k i) :=
  (early s d h z k i u l).raw.trans (KillPin.written s (tag d h) z _).raw.symm

variable {d h z} {k : Nat} {y : Bits}

theorem generated (e : Renew.spin (tag d h) z k=some y) :
    writes s (row s d h z) k=y := by
  obtain ⟨_,_,a,_,_,b⟩ := KillPin.front s e
  rw [writes,earlyRead _ _ _ _ _ _ (by decide) (by unfold turns;omega),
    earlyRead _ _ _ _ _ _ (by decide) (by unfold turns;omega),Fresh.firstPin a,Fresh.firstPin b]
  rfl

theorem crossed (e : Renew.spin (tag d h) z k=some y) (j : Nat) (l : j<s.later.length) :
    let x := row s d h z
    let n := cross s k j
    raw x (n 0)=y.1 ∧ raw x (n 1)=(y.1 ^^ bit (old s k) j) ∧
      raw x (n 2)=y.1 ∧ raw x (n 3)=y.2 := by
  obtain ⟨a,b,c,f,_⟩ := KillPin.crossed s e j l
  have g (i : Nat) := (same s d h z i).1
  simp only [g,Fresh.firstPin a,Fresh.firstPin b,Fresh.firstPin c,Fresh.firstPin f]
  simp [invert,swap,Bool.xor_comm]

theorem reused (e : Renew.spin (tag d h) z k=some y) :
    let x := row s d h z
    (raw x (reuse s k 0),raw x (reuse s k 1))=writes s x k := by
  obtain ⟨a,b⟩ := used s e
  dsimp only
  rw [generated s e,(same _ _ _ _ _).1,(same _ _ _ _ _).1,Fresh.firstPin a,Fresh.firstPin b]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
