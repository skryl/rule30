import Rule30.DoubleRelayRadixRead

/-!
The low digit is data. The arithmetic round starts and returns at
one common label. Its first transfer writes the full value into X.
At the end of division the quotient is still in Y when the literal
low bit selects the next correction.
-/
namespace Rule30.Two.RelayRadix
open RelayDigit (Job work low tail pairTime period center)
open Feedback.Five (detector)

def Active (h : Table) (w : Nat) (a : Digit) (d : Nat) (z : Row) :=
  RelayDigit.Active (compile h) (work w) a d z

def loaded (w : Nat) (a : Digit) : Config PC := ⟨.pull,4*w+value a,0⟩
def loadTime (w : Nat) (a : Digit) := 130*w+2*value a
def quotient (w : Nat) (a : Digit) := (4*w+value a)/2
def tested (w : Nat) (a : Digit) : Config PC :=
  ⟨test (half (low w) a) a.2,0,quotient w a⟩
def site (w d : Nat) := center (tail w) d+7

theorem formula (w : Nat) (a : Digit) :
    quotient w a=4*(w/2)+value (half (low w) a) ∧
    (4*w+value a)%2=a.2.toNat ∧ quotient w a%4=value (half (low w) a) := by
  rcases a with ⟨g,c⟩
  cases g <;> cases c <;> by_cases b : w%2=1 <;>
    simp [quotient,value,half,low,b] <;> omega

theorem sourceTest (w : Nat) (a : Digit) : source (tail w) a=tested w a := by
  have q : low (w%2)=low w := by simp [low]
  rw [tail,source,q,tested,(formula w a).1,show w%2/2=0 by omega]

variable {h : Table} {w d t : Nat} {a : Digit} {x y z : Row} {c : Bool}

theorem installed (h : Table) (w : Nat) (a : Digit) :
    Active h w a (RelayDigit.pad (RelayDigit.train (compile h) (work w))) (row h w a) :=
  RelayDigit.active (compile h) w a

theorem Active.entry (v : Active h w a d z) (l : 0<w) : View h (entry w a) z := by
  rw [← entered _ _ l];exact view v

theorem Active.role (v : Active h w a d z) :
    RelayDigit.probe z (center (work w) d)=a := RelayDigit.Active.observe v

private theorem moving (x y : Nat) (v : RelayDigit.Active (compile h) (.load x y) a d z) :
    RelayDigit.Active (compile h) (.load (x+y) 0) a d (run z (130*y)) := by
  induction y generalizing x z with
  | zero => exact v
  | succ y ih =>
    rw [show 130*(y+1)=130+130*y by omega,run_add,show x+(y+1)=x+1+y by omega]
    exact ih (x+1) (v.next (by cases x <;> rfl))

private theorem allPaid (h : Table) (w : Nat) (a : Digit) :
    Path h a ⟨.pull,4*w,value a⟩ (2*value a) (loaded w a) := by
  rcases a with ⟨g,c⟩
  cases g <;> cases c <;> apply checked <;>
    simp [checks,loaded,perform,Two.step,program,value,Bool.toNat]

theorem Active.paid (v : Active h w a d z) (l : 0<w) :
    View h (loaded w a) (run z (loadTime w a)) := by
  have r := moving (h:=h) 0 w v
  rw [Nat.zero_add] at r
  rw [loadTime,run_add,← (allPaid h w a).reach]
  cases w with
  | zero => contradiction
  | succ n =>
    simpa [source] using during (t:=2*value a) r rfl (by rw [count];omega)

theorem Active.test (v : Active h w a d z) (l : 0<w) :
    View h (tested w a) (run z (pairTime w)) ∧
    run z (pairTime w) (site w d)=a.2 := by
  have r := RelayDigit.Active.transferred v l
  rw [← sourceTest]
  refine ⟨view r,?_⟩
  obtain ⟨x,g,s⟩ := r
  rw [s,site,g.credit]

theorem Active.next (v : Active h w a d z) (l : 0<w) :
    Active h (w/2) (apply h (low w) a) d (run z (period w)) := by
  have f := RelayDigit.Active.returned v l
  rw [compiled] at f
  exact f

theorem round (v : Active h w a d z) (l : 0<w) :
    View h (entry w a) z ∧
    View h (loaded w a) (run z (loadTime w a)) ∧
    View h (tested w a) (run z (pairTime w)) ∧
    run z (pairTime w) (site w d)=a.2 ∧
    Active h (w/2) (h.write (half (low w) a) a.2) d (run z (period w)) :=
  ⟨v.entry l,v.paid l,(v.test l).1,(v.test l).2,v.next l⟩

theorem Active.reverse (v : Active h w (true,c) d z) (l : 0<w) :
    let y := Recurrent.toggle (run z (pairTime w)) (site w d)
    y (site w d)=(!c) ∧ View h (tested w (true,!c)) y ∧
    Active h (w/2) (apply h (low w) (true,!c)) d (run y 390) ∧
    ∀ t<390, ¬detector.fires (run y t) := by
  have r := (RelayDigit.Active.transferred v l).flip
  obtain ⟨b,f,k,t⟩ := RelayDigit.lastTurn w
  have a := r.next k
  rw [Job.apply,b,f,t] at a
  change RelayDigit.Active _ _ (RelayDigit.advance (compile h) (low w) (true,!c)) _ _ at a
  rw [compiled] at a
  dsimp only
  refine ⟨by rw [Recurrent.toggle,if_pos rfl,(v.test l).2],?_,a,?_⟩
  · rw [← sourceTest];exact view r
  obtain ⟨x,g,e⟩ := r
  intro i hi;rw [site,e];exact g.early (by omega)

theorem oneSite (h : Table) (w : Nat) (i : Int) :
    row h w (true,true) i≠row h w (true,false) i ↔
      i=6*↑(RelayDigit.size (compile h) w)+7 := RelayDigit.oneSite _ _ _

theorem pulse (h : Table) (w : Nat) (a : Digit) (t : Nat) :
    detector.fires (run (row h w a) t) ↔ t=13*RelayDigit.size (compile h) w+4 ∧
      h.accept (RelayDigit.evaluate (compile h) w a)=true := RelayDigit.pulse _ _ _ _

end Rule30.Two.RelayRadix
