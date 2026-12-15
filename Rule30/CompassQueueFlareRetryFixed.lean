import Rule30.CompassQueueFlareRetryPlate

/-! A single stationary test, the conjunction of twelve specified
cell values. The test uses no moving address, time or earlier samples. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
open Center.Reverse (word)
open Watched.Control.Motion.Vault.Ray (walk)
open Fast (Top)

def Fires (x : Row) := Gate x ∧ word x 844 3=0

theorem gate (x : Row) : Gate x ↔ picks.all (fun p => x ↑p.1==p.2)=true := by
  simp [Gate,List.all_eq_true]

theorem test {x : Row} {t : Nat} (h : Wind x t) : Fires x ↔
    (t=0 ∧ Gate x ∧ word x 844 3=0) ∨ (t=790 ∧ word x 844 3=0) := by
  constructor
  · rintro ⟨p,u⟩
    rcases only h p with rfl|rfl
    · exact .inl ⟨rfl,p,u⟩
    exact .inr ⟨rfl,u⟩
  rintro (⟨_,p,u⟩|⟨rfl,u⟩)
  · exact ⟨p,u⟩
  exact ⟨openAt h,u⟩

theorem sample {x : Row} {r : Int} {z : Nat} (h : Top x r z) (u : Nat) :
    word (run x u) (r+↑u+12) 3=(walk z u>>>12)%8 := by
  have p : Top (run x u) (r+↑u) (walk z u) := by
    intro i
    rw [show r+↑u+↑i=r+↑i+↑u by omega]
    exact h.run u i
  exact Rounds.packed (p.higher 12) 3

variable (a b : Bool)

theorem initial : Fires (start a b) ↔ a=true := by
  rw [Fires,gate]
  cases a <;> cases b <;> decide +kernel

def octal (a b : Bool) := if a then (if b then 2 else 1) else (if b then 0 else 6)

set_option maxRecDepth 5000 in
theorem late : word (run (start a b) 790) 844 3=octal a b := by
  rw [show (844:Int)=42+↑(790:Nat)+12 by decide,sample (upper a b)]
  cases a <;> cases b <;> decide +kernel

theorem exact (t : Nat) : Fires (run (start a b) t) ↔
    (a=true ∧ t=0) ∨ (a=false ∧ b=true ∧ t=790) := by
  have p : Wind (run (start a b) t) t := cold (prepared _) t
  rw [test p]
  by_cases e : t=0
  · rw [e,run]
    change (0=0 ∧ Fires (start a b)) ∨ _ ↔ _
    rw [initial]
    simp
  by_cases f : t=790
  · rw [f,late]
    cases a <;> cases b <;> simp [octal]
  simp [e,f]

theorem agrees (t : Nat) :
    Fires (run (start a b) t) ↔ Edge.firstFlag (board 0 a b) t := by
  rw [exact,Edge.timing]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
