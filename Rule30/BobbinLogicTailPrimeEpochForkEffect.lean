import Rule30.BobbinLogicTailPrimeEpochForkCode

/-!
The command acts on actual receiver cells. The output digit first
drives a neighboring copy and controlled reset. The same selector
and digit are present again twelve ticks later when the next
instruction can start.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Script

def Seen (x : Row) (c d : Bool) :=
  ∀j : Nat,65≤j → j<122 → x j=(state c d).testBit j

def Fired (x : Row) (c d : Bool) :=
  let j := (↑(address c):Int)
  Seen x c d ∧ ray x 1 (j+2)=(!d) ∧
    ray x 2 (j+3)=(d && !ray x 1 (j+3))

variable {x y : Row} {a b c d u : Bool} {i : Instruction}

theorem Seen.values (s : Seen x c d) :
    x 65=c ∧ x 115=(c && d) ∧ x 121=d ∧ x (↑(address c))=d := by
  have e := s 65 (by decide) (by decide)
  have f := s 115 (by decide) (by decide)
  have g := s 121 (by decide) (by decide)
  have h := s (address c) (by cases c <;> decide) (by cases c <;> decide)
  change x 65=_ at e
  change x 115=_ at f
  change x 121=_ at g
  rw [e,f,g,h]
  cases c <;> cases d <;> decide

theorem Seen.of (s : Holds x 122 (state c d)) : Seen x c d :=
  fun j _ h => s.known j h

theorem Seen.pull (s : Seen y c d) (e : Equal x y) : Seen x c d :=
  fun j l r => (e _ (by omega)).trans (s j l r)

theorem Fired.pull (s : Fired y c d) (e : Equal x y)
    (u : Equal (ray x 1) (ray y 1)) (v : Equal (ray x 2) (ray y 2)) : Fired x c d := by
  have l : 65≤(↑(address c):Int) := by cases c <;> decide
  refine ⟨s.1.pull e,?_,?_⟩
  · exact (u _ (by omega)).trans s.2.1
  rw [v _ (by omega),u _ (by omega),s.2.2]

theorem fire (h : Holds x 122 (state c d)) : Fired (ray x 12) c d := by
  have g := (first h).2.arm 12 (by decide)
  have r := Seen.of (repeats h 1)
  change Seen (ray x 12) c d at r
  have t := g.copy 0
  have v := g.control 0
  rw [Transit.Wake.start,r.values.2.2.2] at t v
  exact ⟨r,t,v⟩

theorem action (h : Active x (drive a b)) :
    Fired (ray x 150) (x 65) (pick (x 65) a b) ∧
    Seen (ray x 162) (x 65) (pick (x 65) a b) := by
  have q := (prepared x a b).install
  have l := fire q
  have u := Seen.of (repeats q 2)
  rw [←Carrier.add] at l u
  refine ⟨l.pull (stream h _ (by decide)) ?_ ?_,u.pull (stream h _ (by decide))⟩
  · rw [←Carrier.add,←Carrier.add]
    exact stream h _ (by decide)
  rw [←Carrier.add,←Carrier.add]
  exact stream h _ (by decide)

theorem effect (h : Active x (packet i u)) :
    let c := i.update u (x 65)
    let d := i.write u c
    Fired (ray x 156) c d ∧ Seen (ray x 168) c d := by
  obtain ⟨e,g⟩ := packet.step h
  have z := action g
  rw [e,←Carrier.add,←Carrier.add,
    show pick (i.update u (x 65)) (i.write u false) (i.write u true)=
        i.write u (i.update u (x 65)) by cases i.update u (x 65) <;> rfl] at z
  exact z

end Script
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
