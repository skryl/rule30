import Rule30.BobbinRelayRailTwinStageFiveProgram

/-!
A short directed merge for each pair of states. Only the source state
changes. The other four, including the destination, stay unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def merge : State → State → Block
  | 0,0 => []
  | 0,1 => [.turn,.mix,.turn,.turn,.turn,.tri,.swap]
  | 0,2 => [.turn,.swap,.mix,.tri,.turn,.tri,.turn]
  | 0,3 => [.turn,.turn,.turn,.swap,.mix,.swap,.turn,.turn]
  | 0,4 => [.turn,.turn,.mix,.turn,.turn,.turn]
  | 1,0 => [.turn,.mix,.turn,.turn,.turn,.turn]
  | 1,1 => []
  | 1,2 => [.mix,.tri,.swap,.tri,.tri]
  | 1,3 => [.turn,.tri,.mix,.tri,.turn,.tri,.tri]
  | 1,4 => [.tri,.swap,.mix,.swap,.tri,.tri]
  | 2,0 => [.turn,.swap,.mix,.turn,.turn,.turn,.turn,.mix]
  | 2,1 => [.mix]
  | 2,2 => []
  | 2,3 => [.tri,.tri,.mix,.tri]
  | 2,4 => [.tri,.mix,.tri,.tri]
  | 3,0 => [.tri,.tri,.turn,.mix,.tri,.tri,.turn]
  | 3,1 => [.swap,.mix,.swap]
  | 3,2 => [.tri,.tri,.mix,.tri,.swap]
  | 3,3 => []
  | 3,4 => [.swap,.tri,.mix,.tri,.tri,.swap]
  | 4,0 => [.turn,.turn,.mix,.turn,.swap,.turn,.turn]
  | 4,1 => [.turn,.turn,.swap,.mix,.tri,.turn,.tri]
  | 4,2 => [.tri,.mix,.tri,.swap,.tri]
  | 4,3 => [.turn,.turn,.turn,.mix,.turn,.turn]
  | 4,4 => []

theorem merged (a b i : State) :
    apply (merge a b) i=(if i=a then b else i) ∧
    ticks (merge a b)≤104 ∧ span (merge a b)≤152 := by
  decide +revert +kernel

theorem addTicks (v w : Block) : ticks (v++w)=ticks v+ticks w := by
  induction v with
  | nil => simp [ticks]
  | cons o v ih => rw [List.cons_append,ticks,ticks,ih,Nat.add_assoc]

theorem addSpan (v w : Block) : span (v++w)=span v+span w := by
  induction v with
  | nil => simp [span]
  | cons o v ih => rw [List.cons_append,span,span,ih,Nat.add_assoc]

def unused (a b c d e : State) :=
  if 0≠a ∧ 0≠b ∧ 0≠c ∧ 0≠d ∧ 0≠e then (0 : State) else
  if 1≠a ∧ 1≠b ∧ 1≠c ∧ 1≠d ∧ 1≠e then (1 : State) else
  if 2≠a ∧ 2≠b ∧ 2≠c ∧ 2≠d ∧ 2≠e then (2 : State) else
  if 3≠a ∧ 3≠b ∧ 3≠c ∧ 3≠d ∧ 3≠e then (3 : State) else 4

theorem missing (a b c d e : State) :
    ¬(a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e) →
      let u := unused a b c d e
      u≠a ∧ u≠b ∧ u≠c ∧ u≠d ∧ u≠e := by
  decide +revert +kernel

theorem cases5 (i : State) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert +kernel

theorem fresh (g : State → State) (h : ¬Rail.OneToOne g) :
    ∀i,unused (g 0) (g 1) (g 2) (g 3) (g 4)≠g i := by
  have q := missing (g 0) (g 1) (g 2) (g 3) (g 4) (by
    intro p
    apply h
    intro i j eq
    obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := p
    rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
      rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | (symm at eq;contradiction))
  intro i
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl
  · exact q.1
  · exact q.2.1
  · exact q.2.2.1
  · exact q.2.2.2.1
  · exact q.2.2.2.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
