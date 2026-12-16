import Rule30.QueueVetoGateControl

/-! Every classified word occurs at the first permitted contact time.
No edits are made to any of these trajectories. -/
namespace Rule30.QueueVeto.Gate
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink Ancestry
variable {x : Row} {b : Int} {p t z : Nat}

def examples : List Nat := [0x88,0x228,0x398,0xf8,0x888,0x8,0x408,0x98,
  0xf98,0x488,0x268,0x1f98,0x388,0x128]

private def seen (z : Nat) (_ y : Nat) := agree 9 y z

private theorem available : ∀ v∈words, ∃ z∈examples,
    inspect (seen v) 8 8 z=true ∧ inspect on 16 8 z=true := by decide +kernel

theorem exact (b : Int) : z∈words ↔ ∃ x : Row,
    Lower x b 8 ∧ First x b 16 ∧ Has (run x 8) (b+1) 9 z ∧ z<512 := by
  constructor
  · intro h
    obtain ⟨v,_,r,u⟩ := available z h
    obtain ⟨_,y,k,w⟩ := inspected r b
    obtain ⟨a,_,s,l⟩ := inspected u b
    refine ⟨lay b 8 v,lower _ _ _,⟨⟨a.2.current,?_⟩,fun i j => (a.1 i j).2⟩,?_,?_⟩
    · rw [l,top]; exact s
    · rw [w]
      have h : Has (lay b (8+8) y) (b+1) 9 y := fun _ _ => (upper ..).symm
      exact h.replace (by decide) k
    exact (show ∀ v∈words, v<512 by decide) z h
  rintro ⟨x,l,f,w,d⟩
  obtain ⟨_,v,h,r⟩ := accepted (t:=8) l f (by decide)
  have e : z=v := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<9
    · exact (w i g).trans (r i g).symm
    have b : v<512 := (show ∀ v∈words, v<512 by decide) v h
    have s : 512≤2^i := Nat.pow_le_pow_right (show (2:Nat)>0 by decide) (show 9≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d s),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b s)]
  exact e.symm ▸ h

end Rule30.QueueVeto.Gate
