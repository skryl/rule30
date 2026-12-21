import Rule30.BobbinLogicTailPrimeEpochForkPulse
import Rule30.BobbinLogicTailPrimeEpochForkThird

/-!
The output of each program is a bit in the selected protected
register itself. Its raw value is observable at address 121 in
both cases, although the protected address need not be 121.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Registers
variable {x : Row} {a b c d : Bool} {t : Nat}

theorem Holds.restart (h : Holds x 122 (state c d)) :
    Holds x 66 (control c) :=
  h.trim (by decide) (by cases c <;> cases d <;> decide)

theorem Holds.locate (h : Holds x 122 (state c d)) :
    slot x 0=9 ∧ slot x 1=↑(address c) ∧ slot x 2=↑(far c) ∧ x (slot x 1)=d := by
  have l := h.restart
  have g := slots l
  refine ⟨g.1,g.2,third l,?_⟩
  rw [g.2,h.known _ (by cases c <;> decide)]
  cases c <;> cases d <;> decide

theorem Program.write (h : Program x a b c) (j : Nat) :
    let y := ray x 138
    slot y 0=9 ∧ slot y 1=↑(address c) ∧ slot y 2=↑(far c) ∧
    ray y (6*j) (slot y 1)=value (pick c a b) j := by
  obtain ⟨l,m,n,z⟩ := h.install.locate
  refine ⟨l,m,n,?_⟩
  have e := (h.execute j).2
  rw [←Carrier.add,m]
  cases c
  · exact e.2.1
  exact e.1

theorem Program.wide (h : Program x a b c) (m firstTime : Nat) (w : Arithmetic.Tape) :
    let pos := slot (ray x 138)
    (∀i,pos i<pos (i+1)) ∧
    ∃ q, firstTime≤q ∧ ∀ k i, i<m →
      ray x (138+3*(q+2^m*k)) (pos i)=w i := by
  simp only [Carrier.add x 138]
  exact (growing h.install.restart m firstTime w).2.2

theorem reading.shift {s : Nat} (h : reading (ray x s) t c d) :
    reading x (s+t) c d := by
  change ray x (s+t) 65=c ∧ ray x (s+t) 115=(c && d) ∧ ray x (s+t) 121=d ∧
    ray x (s+t+3) 115=(!c || d) ∧ ray x (s+t+3) 121=(c || !d)
  rw [Nat.add_assoc,Carrier.add x s t,Carrier.add x s (t+3)]
  exact h
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
