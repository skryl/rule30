import Rule30.BobbinRelayRailTwinJointFront

/-!
Two directly visible output bits. After the front boundary passes,
one more ordinary forward sample on the very same ray exposes the
rear input. Two neighboring cells also carry the operands together.
These later signals are verified for the specific one-cell inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 15000

def value (a b : Bool) (t i : Nat) :=
  (Repeat.manyBits (List.replicate t cold) (image a b)).testBit i

theorem read (a b : Bool) (s : Tape) (t i : Nat) (l : i<1917) :
    atTime (source a b s) (11+t) i=value a b t i := by
  rw [run_eq,steps_add]
  simpa only [Nat.zero_add] using prefix_steps (l:=1915) (full a b s) t i l

theorem operands (a b : Bool) (s : Tape) :
    Rule30.run (row (source a b s)) 1510 (-387)=a ∧
    Rule30.run (row (source a b s)) 1510 (-388)=b := by
  have f : value a b 1499 1897=a ∧ value a b 1499 1898=b := by
    cases a <;> cases b <;> decide +kernel
  exact ⟨(read a b s 1499 1897 (by decide)).trans f.1,
    (read a b s 1499 1898 (by decide)).trans f.2⟩

theorem second (a b : Bool) (s : Tape) :
    Rule30.run (row (source a b s)) 1525 (-391)=b := by
  have f : value a b 1514 1916=b := by
    cases a <;> cases b <;> decide +kernel
  exact (read a b s 1514 1916 (by decide)).trans f

theorem pair_gate (a b : Bool) (s : Tape) :
    Rule30.run (row (source a b s)) 1526 (-390)=(!(a && b)) := by
  have f : value a b 1515 1916=(!(a && b)) := by
    cases a <;> cases b <;> decide +kernel
  exact (read a b s 1515 1916 (by decide)).trans f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
