import Rule30.LampEchoClock

/-!
An exact finite calculation for all eight combinations of the distant
input, the first comparison setting and the second comparison setting.
A prefix argument carries the result to arbitrary appended data.
-/
namespace Rule30.Quick.LampEcho

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

abbrev Five (x : Nat) (a b c d e : Bool) :=
  x.testBit 0=a ∧ x.testBit 1=b ∧ x.testBit 2=c ∧ x.testBit 3=d ∧ x.testBit 4=e

def tap (x : Nat) := sweep (Quick.next x) 3
def gateway (x : Nat) (s : Bool) := changeBit (tap x) 19 s
def first (x : Nat) (s : Bool) := phase 3 (gateway x s) 45
def write (x : Nat) (s : Bool) := Quick.next (first x s)
def register (x : Nat) (s v : Bool) := changeBit (write x s) 0 v
def second (x : Nat) (s v : Bool) := phase 0 (register x s v) 16

abbrev Check (x : Nat) (b s v : Bool) :=
  (tap x).testBit 19=b ∧
  Clean 3 (gateway x s) 45 ∧
  Five (first x s) true true false s true ∧
  Five (write x s) s s false s false ∧
  Clean 0 (register x s v) 16 ∧
  Five (second x s v) true true (!v) false true

private theorem table : ∀ b s v : Bool, Check (result b) b s v := by decide +kernel

private theorem five {x y : Nat} {a b c d e : Bool}
    (h : Agree x y 5) (f : Five y a b c d e) : Five x a b c d e := by
  unfold Five
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  exact f

theorem check (b s v : Bool) (u : Nat) : Check (memory b u) b s v := by
  obtain ⟨a,c,d,e,f,g⟩ := table b s v
  have ta : Agree (tap (memory b u)) (tap (result b)) 149 := (headword b u).sweep.sweep
  have ga := changeOf ta 19 s
  have fi : Agree (first (memory b u) s) (first (result b) s) 104 :=
    approach 3 ga (by decide)
  have wr : Agree (write (memory b u) s) (write (result b) s) 96 := fi.sweep
  have re := changeOf wr 0 v
  refine ⟨(ta 19 (by decide)).trans a,cleanOf ga (by decide) c,
    five (fi.smaller (by decide)) d,five (wr.smaller (by decide)) e,
    cleanOf re (by decide) f,?_⟩
  exact five (approach 0 re (by decide)) g

end Rule30.Quick.LampEcho
