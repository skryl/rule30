import Rule30.DoubleRelayReelFourWrite

/-!
Counterfactual control of the ring. A single edit at the B contact two
or more visits into any trajectory reverses the D contact on every
subsequent visit, even under a shared schedule of later pin edits.
No intervention occurs in the autonomous feedback theorem.
-/
namespace Rule30.DoubleRelay.Reel.Four
set_option Elab.async false
namespace Mode

def band : Mode → Bool
  | eleven | fourteen => true
  | _ => false

def bit (m : Mode) : Bool := m.value.2.2.2
def move (m : Mode) (p : Bool) := if p then m.struck else m.next

theorem stable (m : Mode) (p : Bool) : (m.move p).band=m.band := by
  cases m <;> cases p <;> rfl

theorem parity (m : Mode) (p : Bool) : (m.move p).bit=(m.bit ^^ m.band ^^ p) := by
  cases m <;> cases p <;> rfl

theorem reached (s : State) : ∃ m : Mode, states s 2=m.value := by
  have e (a b c d : Bool) : let w := states (a,b,c,d) 2
      w=off.value ∨ w=seven.value ∨ w=thirteen.value ∨ w=eleven.value ∨ w=fourteen.value :=
    by decide +revert +kernel
  obtain ⟨a,b,c,d⟩ := s
  rcases e a b c d with h|h|h|h|h
  · exact ⟨off,h⟩
  · exact ⟨seven,h⟩
  · exact ⟨thirteen,h⟩
  · exact ⟨eleven,h⟩
  · exact ⟨fourteen,h⟩

def trace (m : Mode) (f : Nat → Bool) : Nat → Mode
  | 0 => m
  | k+1 => (trace m f k).move (f k)

theorem same (m : Mode) (f : Nat → Bool) (k : Nat) : (m.trace f k).band=m.band := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trace,stable,ih]

theorem difference (m : Mode) (f : Nat → Bool) (k : Nat) :
    (m.struck.trace f k).bit ≠ (m.next.trace f k).bit := by
  induction k with
  | zero => rw [trace,trace];cases m <;> decide +kernel
  | succ k ih =>
    have e : m.struck.band=m.next.band := by cases m <;> rfl
    have g (a b c d : Bool) : a≠b → (a ^^ c ^^ d) ≠ (b ^^ c ^^ d) :=
      by decide +revert +kernel
    rw [trace,trace,parity,parity,same,same,e]
    exact g _ _ _ _ ih

end Mode

def control (x : Row) (f : Nat → Bool) : Nat → Row
  | 0 => x
  | k+1 => let y := control x f k
           if f k then triggered y else frame y 1

variable {m : Mode} {x : Row} {s : State}

theorem Live.staged (h : Live x s) (k : Nat) :
    ∃ m : Mode, Live (frame x (2+k)) m.value := by
  induction k with
  | zero =>
    obtain ⟨m,v⟩ := Mode.reached s
    exact ⟨m,v ▸ h.again 2⟩
  | succ k ih =>
    obtain ⟨m,g⟩ := ih
    refine ⟨m.next,?_⟩
    rw [show 2+k.succ=2+k+1 by omega,frame,visit_add]
    change Live (frame (frame x (2+k)) 1) _
    rw [Four.step,← Mode.moves]
    exact g.step

theorem Live.controlled (h : Live x m.value) (f : Nat → Bool) (k : Nat) :
    Live (control x f k) (m.trace f k).value := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [control,Mode.trace,Mode.move]
    cases e : f k
    · exact
        (show Live (frame (control x f k) 1) (m.trace f k).next.value from
          by rw [Four.step,← Mode.moves];exact ih.step)
    · exact ih.trigger

theorem untouched (x : Row) (k : Nat) :
    control x (fun _ => false) k=frame x k := by
  induction k with
  | zero => exact (visit_zero 5 3 x).symm
  | succ k ih =>
    rw [control,ih]
    exact (visit_add 5 3 x k 1).symm

theorem Live.contact (h : Live x m.value) : x 14=(!m.bit) := by
  have e : (!x 14)=m.bit := congrArg (fun s : State => s.2.2.2) h.here.read
  rw [← e,Bool.not_not]

/-- At the same later pin settings the two physical D contacts always differ.
The branch at the chosen visit is the one-site intervention at (+1,13). -/
theorem Live.persistent (h : Live x s) (k : Nat) (f : Nat → Bool) (j : Nat) :
    let y := frame x (2+k)
    control (triggered y) f j 14 ≠ control (frame y 1) f j 14 := by
  obtain ⟨m,g⟩ := h.staged k
  have ordinary : Live (frame (frame x (2+k)) 1) m.next.value := by
    rw [Four.step,← Mode.moves]
    exact g.step
  dsimp only
  rw [(g.trigger.controlled f j).contact,(ordinary.controlled f j).contact]
  exact fun e => m.difference f j (Bool.not_inj e)

theorem Live.single (h : Live x s) (k j : Nat) :
    frame (triggered (frame x (2+k))) j 14 ≠ frame x (2+k+1+j) 14 := by
  have e := h.persistent k (fun _ => false) j
  dsimp only at e
  rw [untouched,untouched] at e
  unfold frame
  rw [visit_add 5 3 x (2+k+1) j,visit_add 5 3 x (2+k) 1]
  exact e

/-- Given an external target for the D contact, one B intervention bit
per visit suffices. This is a counterfactual experiment. -/
def schedule (m : Mode) (u : Nat → Bool) (k : Nat) := u k ^^ m.band ^^ u (k+1)

theorem Live.follow (h : Live x m.value) (u : Nat → Bool) (first : u 0=x 14) (k : Nat) :
    control x (schedule m u) k 14=u k := by
  let f := schedule m u
  change control x f k 14=u k
  rw [(h.controlled f k).contact]
  induction k with
  | zero => exact h.contact.symm.trans first.symm
  | succ k ih =>
    have e (a b c : Bool) : (!(a ^^ b ^^ ((!a) ^^ b ^^ c)))=c := by decide +revert +kernel
    rw [Mode.trace,Mode.parity,Mode.same,show f k=(u k ^^ m.band ^^ u (k+1)) by rfl,← ih]
    exact e _ _ _

set_option maxHeartbeats 2000000 in
/-- No single input packet site, in either polarity, is uniformly a copy
of any one of the four next digits. -/
theorem noCopy (i : Fin 16) (j : Fin 4) (p : Bool) :
    ¬ ∀ a b c d : Bool, ((code (a,b,c,d)).testBit i.val ^^ p)=
      (number (update (a,b,c,d))).testBit j.val := by
  decide +revert +kernel

end Rule30.DoubleRelay.Reel.Four
