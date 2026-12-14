import Rule30.MotorTripleTable

/-! Three consecutive uses of the same physical controller. At tick 44
the three inputs have become a reversible triple. At tick 45 Rule 30
uses the updated target to flip C exactly on a two-bit zero test. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Triple

def launch (a b c : Bool) (u : Nat) := start 19 (input a b c u)

theorem inputs (a b c : Bool) (u : Nat) :
    let x := launch a b c u
    x 111=a ∧ x 112=b ∧ x 139=c ∧ run x 11 109=nand a b := by
  let z := input a b c u
  obtain ⟨p,q,r⟩ := literal_input a b c u
  refine ⟨(literal 19 z 0).trans p,(literal 19 z 1).trans q,(literal 19 z 28).trans r,?_⟩
  have h := code_cell 19 z (i:=5) (by decide)
  unfold z at h
  rw [first_code] at h
  cases e : nand a b <;> rw [e] at h <;> exact h

theorem stage1 (a b c : Bool) (u : Nat) :
    run (launch a b c u) 22=start 21 (one a b c u) :=
  cycle 19 (live1 a b c u)

theorem write (a b c : Bool) (u : Nat) :
    let y := run (launch a b c u) 22
    y 113=insert a b ∧ y 115=a ∧ y 135=c := by
  dsimp only
  rw [stage1]
  obtain ⟨p,q,r⟩ := stored a b c u
  exact ⟨(literal 21 _ 0).trans p,(literal 21 _ 2).trans q,(literal 21 _ 22).trans r⟩

theorem stage2 (a b c : Bool) (u : Nat) :
    run (launch a b c u) 44=start 23 (twoWords a b c u) := by
  rw [show (44:Nat)=22+22 by decide,run_add,stage1]
  exact cycle 21 (live2 a b c u false)

theorem triple (a b c : Bool) (u : Nat) :
    let z := run (launch a b c u) 44
    z 116=a ∧ z 126=gate a b c ∧ z 127=(!(b || c)) ∧ z 128=(!b) := by
  dsimp only
  rw [stage2]
  obtain ⟨p,q,r,s⟩ := controls a b c u
  exact ⟨(literal 23 _ 1).trans p,(literal 23 _ 11).trans q,
    (literal 23 _ 12).trans r,(literal 23 _ 13).trans s⟩

theorem preserved_inputs (a b c : Bool) (u : Nat) :
    let z := run (launch a b c u) 44
    (z 116,!z 128,z 126 ^^ insert (z 116) (!z 128))=(a,b,c) := by
  dsimp only
  obtain ⟨p,q,_,s⟩ := triple a b c u
  rw [p,q,s,Bool.not_not,gate,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem tested (a b c : Bool) (u : Nat) :
    run (launch a b c u) 45 127=zero a b c := by
  obtain ⟨_,q,r,s⟩ := triple a b c u
  rw [show (45:Nat)=44+1 by rfl,run,step,show (127:Int)-1=126 by decide,
      show (127:Int)+1=128 by decide,q,r,s]
  cases a <;> cases b <;> cases c <;> decide

theorem stage3 (a b c : Bool) (u : Nat) :
    run (launch a b c u) 66=start 25 (payload (twoWords a b c u)) := by
  rw [show (66:Nat)=44+22 by decide,run_add,stage2]
  exact cycle 23 (live3 a b c u false)

theorem stage4 (a b c : Bool) (u : Nat) :
    (∃ z, run (launch a b c u) 88=start 27 z) ↔ (a || !b)=true := by
  rw [show (88:Nat)=66+22 by decide,run_add,stage3]
  exact (cycle_iff 25 _).trans (by rw [live4])

/-- Only the just-written cell is changed at tick 22. The second reset
still succeeds and the target at tick 44 is complemented. -/
theorem use_write (a b c d : Bool) (u : Nat) :
    let z := run (flipAt d 113 (run (launch a b c u) 22)) 22
    z 126=(gate a b c ^^ d) ∧ ∃ w, z=start 23 w := by
  dsimp only
  rw [stage1,show (113:Int)=21+92 by decide,changed_start,cycle _ (live2 a b c u d)]
  exact ⟨(literal 23 _ 11).trans (update a b c u d),_,rfl⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Triple
