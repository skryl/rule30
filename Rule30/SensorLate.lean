import Rule30.SensorPlan

namespace Rule30.Sensor.Plan.Late

def low : Nat := 0x3fe104a5226adb8356dd04260000007a2c2f717b81d12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000001000000000006e133f2544307657926048aecaf5305c1f20200000000000000000000002096cef3c8f000000000000000000000000000000000000000000000000000000000000000000000000000000501b139ad8a6a12888723c6036c06ef710558f2ec3d47829b6483833693a84113ebf792be1a78130b5a6173ad43e32a20000000000000000002ffc61ab8410d9430c64b3f5068cc80e9618e9c1f0049efd68b03c0000000000000100000000000000200000000000000000000000000000000000000000000000000003d7df9bf3291214fafa45a8184f275664f4a0f080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000800000400000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000264c671f76d838100000000000000000000000000000000000004000000000000000011dd39048cdb4255d74c6224f6372099a5627922cc44547dd7a0b7a5439cf61ff5d3b2548725301414e8edc2b9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fa
def high : Nat := low ||| (1 <<< 5651)

/-- The only variable cell is site 5656. -/
def key (s : Bool) := if s then high else low

def stream (s : Bool) := if s then 0x628000000000000000 else 0x8e0000000000000000

def seedRow (s : Bool) := row false (key s)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 40000000 in
private theorem yes : verify false (packed high) 0x628000000000000000 72=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 40000000 in
private theorem no : verify false (packed low) 0x8e0000000000000000 72=true := by decide +kernel

theorem checked (s : Bool) : verify false (packed (key s)) (stream s) 72=true := by
  cases s
  · exact no
  exact yes

theorem exposed (s : Bool) (j : Nat) :
    seedRow s (1+↑j)=(packed (key s)).testBit j :=
  loaded false _ _ Nat.lt_log2_self j

theorem isolated (i : Int) :
    seedRow false i≠seedRow true i ↔ i=5656 := by
  by_cases h : i≤0
  · rw [seedRow,seedRow,row,row,seed,seed,if_pos h,if_pos h]
    simp;omega
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [exposed,exposed]
  by_cases e : j=5655
  · subst j;exact iff_of_true (by decide +kernel) (by decide)
  simp only [key,if_true,Bool.false_eq_true,if_false,packed,high,Nat.testBit_or,
    Nat.testBit_shiftLeft]
  have p : (1:Nat).testBit (j-4-5651)=false ∨ j-4<5651 := by
    by_cases g : j-4<5651
    · exact Or.inr g
    exact Or.inl (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1<2^1 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))))
  rcases p with p|p
  · simp [p,show 1+↑j≠(5656:Int) by omega]
  simp [show ¬5651≤j-4 by omega,show 1+↑j≠(5656:Int) by omega]

theorem site (s : Bool) : seedRow s 5656=s := by
  rw [show (5656:Int)=1+↑(5655:Nat) by decide,exposed]
  cases s <;> decide +kernel

def pulses (s : Bool) (t : Nat) : Prop :=
  if s then t=23505 ∨ t=24251 ∨ t=25743 ∨ t=26116
  else t=24251 ∨ t=24624 ∨ t=24997 ∨ t=26489

private theorem instants :
    ∀ s : Bool, ∀ n : Fin 72, (stream s).testBit n.val=true ↔ pulses s (373*n.val+6) := by
  unfold pulses
  decide +kernel

theorem transcript (s : Bool) (t : Nat) (ht : t<26856) :
    (alarm false).fires (run (seedRow s) t) ↔ pulses s t := by
  rw [seedRow,reports (checked s) _ (by omega)]
  constructor
  · rintro ⟨n,rfl,p⟩
    exact (instants s ⟨n,by omega⟩).mp p
  intro p
  have e : t=373*(t/373)+6 := by
    cases s <;> simp [pulses] at p <;> omega
  exact ⟨t/373,e,(instants s ⟨t/373,by omega⟩).mpr (by dsimp;rw [←e];exact p)⟩

theorem delayed (s : Bool) (t : Nat) (ht : t≤23505) :
    (alarm false).fires (run (seedRow s) t) ↔ t=23505 ∧ s=true := by
  rw [transcript _ _ (by omega)]
  cases s <;> simp [pulses] <;> omega

theorem branch (s : Bool) :
    let z := run (seedRow s) 23535
    (ReturnMemory.In z (-19) true ↔ s=true) ∧
    (ReturnMemory.Out z (-11) false ↔ s=false) := by
  have h := Plan.branch (checked s) 63 (by decide)
  rw [show (stream s).testBit 63=s by cases s <;> decide] at h
  exact h

end Rule30.Sensor.Plan.Late
