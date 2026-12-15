import Rule30.DoubleRelayMassRead

/-!
At the Y-empty test and after every completed conversion group,
site 6 holds the complemented debit rate and site 7 the credit rate.
A one-site intervention at that test preserves both amounts.
-/
namespace Rule30.Two.RelayMass
open RelayDigit (Job work low slots extent center period answer)
open RelayRadix (Digit spin Active)
open Feedback.Five (detector)

def testTime (w : Nat) := 130*w
def site (w d : Nat) := center (.load w 0) d+7
def conversion (j : Nat) := 130*(j+1)
def waitTime (w : Nat) := 130*(w/2+4)
def port (w d j : Nat) := center (.pair (w-2*j) j) d
def account (w j : Nat) (a : Digit) : Config PC :=
  let r := stepDigitOn (low w) a
  ⟨.pull a.1 r,stride a.1*(w/2-j),weight j r⟩

structure Branch (w d : Nat) (a : Digit) (z : Row) : Prop where
  pos : 0<w
  active : RelayDigit.Active tape (.load w 0) a d z

variable {w d j t : Nat} {a : Digit} {x y z : Row} {c : Bool}

theorem installed (w : Nat) (a : Digit) :
    Active spin w a (RelayDigit.pad (RelayDigit.train tape (work w))) (row w a) :=
  RelayDigit.active _ _ _

theorem entryView (v : Active spin w a d z) (l : 0<w) : View (entry w a) z := by
  rw [← entered _ _ l];exact view v

private theorem moving (x y : Nat) (v : RelayDigit.Active tape (.load x y) a d z) :
    RelayDigit.Active tape (.load (x+y) 0) a d (run z (130*y)) := by
  induction y generalizing x z with
  | zero => exact v
  | succ y ih =>
    rw [show 130*(y+1)=130+130*y by omega,run_add,show x+(y+1)=x+1+y by omega]
    exact ih (x+1) (v.next (by cases x <;> rfl))

theorem branch (v : Active spin w a d z) (l : 0<w) :
    Branch w d a (run z (testTime w)) := by
  have f := moving 0 w v
  rw [Nat.zero_add] at f
  exact ⟨l,f⟩

theorem Branch.test (v : Branch w d a z) :
    View (tested w a) z ∧ z (site w d)=a.2 := by
  have e : source (.load w 0) a=tested w a := by
    have := v.pos;cases w <;> first | omega | rfl
  rw [← e]
  exact ⟨view v.active,congrArg Prod.snd v.active.observe⟩

theorem Branch.flip (v : Branch w d (true,c) z) :
    Branch w d (true,!c) (Recurrent.toggle z (site w d)) :=
  ⟨v.pos,v.active.flip⟩

private theorem advance (n u i : Nat) (v : RelayDigit.Active tape (.pair n u) a d z)
    (l : i≤n/2) :
    RelayDigit.Active tape (.pair (n-2*i) (u+i)) a d (run z (130*i)) := by
  induction i generalizing n u z with
  | zero => simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero,run];exact v
  | succ i ih =>
    rcases n with _|(_|n)
    · omega
    · omega
    rw [show 130*(i+1)=130+130*i by omega,run_add,
      show n+2-2*(i+1)=n-2*i by omega,show u+(i+1)=u+1+i by omega]
    exact ih n (u+1) (v.next rfl) (by omega)

theorem Branch.paid (v : Branch w d a z) (l : j≤w/2) :
    RelayDigit.Active tape (.pair (w-2*j) j) a d (run z (conversion j)) := by
  have p : RelayDigit.Active tape (.pair w 0) a d (run z 130) := by
    have := v.pos
    cases w with
    | zero => omega
    | succ w => exact v.active.next rfl
  have f := advance _ _ _ p l
  rw [Nat.zero_add,← run_add,show 130+130*j=conversion j by unfold conversion;omega] at f
  exact f

theorem Branch.rates (v : Branch w d a z) (l : j≤w/2) :
    let y := run z (conversion j)
    View (account w j a) y ∧ (!y (port w d j+6))=a.1 ∧ y (port w d j+7)=a.2 := by
  have f := v.paid l
  dsimp only
  refine ⟨?_, ?_⟩
  · have g := view f
    rw [source,ledger,show low (w-2*j)=low w by unfold low;rw [show (w-2*j)%2=w%2 by omega],
      show (w-2*j)/2=w/2-j by omega] at g
    exact g
  have r := f.observe
  rcases a with ⟨g,c⟩
  simpa only [RelayDigit.probe,port,Prod.mk.injEq] using r

theorem Branch.next (v : Branch w d a z) :
    Active spin (w/2) (stepDigitOn (low w) a) d (run z (waitTime w)) := by
  have g := v.paid (Nat.le_refl _)
  rw [show w-2*(w/2)=w%2 by omega] at g
  change RelayDigit.Active tape (RelayDigit.tail w) a _ _ at g
  obtain ⟨u,h,k,r⟩ := RelayDigit.lastTurn w
  have f := g.next k
  rw [Job.apply,u,h,r,← run_add,show conversion (w/2)+390=waitTime w by unfold conversion waitTime;omega] at f
  change Active spin (w/2) (RelayDigit.advance (RelayRadix.compile spin) (low w) a) _ _ at f
  rw [RelayRadix.compiled] at f
  exact f

theorem Branch.pulse (v : Branch w d a z) (t : Nat) :
    detector.fires (run z t) ↔
      testTime w+t=13*extent (work w) d+4 ∧ spin.accept a≠answer w := by
  have e := RelayDigit.loadLaw tape a 0 w (by have := v.pos;omega)
  rw [Nat.zero_add] at e
  have f := RelayDigit.loadLaw tape a w 0 (by have := v.pos;omega)
  simp only [Nat.add_zero] at f
  have c : 13*extent (work w) d+4=testTime w+(13*extent (.load w 0) d+4) := by
    unfold extent testTime work;omega
  have r : RelayDigit.last tape (.load w 0) a=RelayDigit.evaluate tape w a := f.2.trans e.2.symm
  obtain ⟨x,b,h⟩ := v.active
  rw [h,b.pulse,RelayDigit.finalMap,RelayDigit.result,RelayDigit.identify,r,c]
  change (t=_ ∧ (if spin.accept (RelayDigit.evaluate (RelayRadix.compile spin) w a) then _ else _)=_) ↔ _
  rw [RelayRadix.result]
  cases spin.accept a <;> cases answer w <;> simp

theorem round (v : Active spin w a d z) (l : 0<w) :
    View (entry w a) z ∧
    View (tested w a) (run z (testTime w)) ∧ run z (testTime w) (site w d)=a.2 ∧
    Active spin (w/2) (stepDigitOn (low w) a) d (run z (period w)) :=
  ⟨entryView v l,(branch v l).test.1,(branch v l).test.2,v.next l⟩

end Rule30.Two.RelayMass
