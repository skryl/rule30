import Rule30.CompassQueueFlareSwitch

/-! The marked instruction now has the empty appendant. This change
preserves all source steps up to the first mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open Pulse (Word)
open CTS (Config next initial halted)
open Relay (tape copies after)

abbrev depth := Relay.depth

def start (w : Word) := initial program w
def atStep (w : Word) (u : Nat) := iterateSource next (start w) u
def Active (s : Config program) := ¬halted s ∧ ¬target.marked s
def lift (s : Config Relay.program) : Config program := ⟨s.phase,s.tape⟩

theorem compatible {s : Config Relay.program} (h : ¬Relay.target.marked s) :
    next (lift s)=lift (next s) := by
  obtain ⟨⟨i,hi⟩,w⟩ := s
  change i<3 at hi
  cases w with
  | nil => rfl
  | cons b w =>
    cases b with
    | false => rfl
    | true =>
      rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
      · rfl
      · exact False.elim (h ⟨rfl,rfl⟩)
      rfl

theorem oneMore (s : Config program) (u : Nat) :
    iterateSource next s (u+1)=next (iterateSource next s u) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih => exact ih (next s)

theorem equal (w : Word) (t : Nat) (h : ∀ u<t, Relay.Active (Relay.atStep w u)) :
    atStep w t=lift (Relay.atStep w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [atStep,oneMore,show iterateSource next (start w) t=_ from ih (fun i l => h _ (by omega)),
      compatible (h t (by omega)).2,Relay.atStep,Relay.atStep,Relay.oneMore]

theorem same (m : Nat) (b : Bool) (u : Nat) (l : u≤depth m) :
    atStep (tape m b) u=lift (Relay.atStep (tape m b) u) :=
  equal _ _ (fun i h => (Relay.arrival m b).2 i (Nat.lt_of_lt_of_le h l))

theorem arrived (m : Nat) (b : Bool) : atStep (tape m b) (depth m)=start (after m b) := by
  rw [same _ _ _ (by omega),(Relay.arrival ..).1];rfl

theorem active (m : Nat) (b : Bool) (u : Nat) (l : u≤depth m) : Active (atStep (tape m b) u) := by
  rw [same m b u l]
  cases b
  · exact Relay.endless m u
  exact (Relay.generated m).1 u l

theorem generated (m : Nat) :
    target.marked (atStep (tape m true) (depth m+1)) ∧
    (atStep (tape m true) (depth m+1)).tape=copies (m+1) := by
  rw [atStep,oneMore,show iterateSource next _ _=_ from arrived m true]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem endless (m u : Nat) : Active (atStep (tape m false) u) := by
  rw [equal _ _ (fun i _ => Relay.endless m i)]
  exact Relay.endless m u

theorem live (m u : Nat) : Active (atStep (copies (m+1)) u) := by
  rw [equal _ _ (fun i _ => Relay.live m i)]
  exact Relay.live m u

def WritesPair (s : Config program) :=
  s.tape.head?=some true ∧ program.rules s.phase=[false,true]

theorem retainedPair {s : Config Relay.program} (h : Relay.WritesPair s) : WritesPair (lift s) := by
  have u : s.phase.val=2 := by
    have e : (if s.phase.val=2 then [false,true] else [true])=[false,true] := h.2
    split at e
    · assumption
    contradiction
  refine ⟨h.1,?_⟩
  change (if s.phase.val=2 then [false,true] else if s.phase.val=0 then [true] else [])=[false,true]
  rw [if_pos u]

theorem writes (m : Nat) (b : Bool) (i : Nat) (l : i≤m) :
    WritesPair (atStep (tape m b) (3*i+2)) := by
  rw [same _ _ _ (by unfold depth Relay.depth;omega)]
  exact retainedPair (Relay.writes m b i l)

theorem forever (m i : Nat) : WritesPair (atStep (copies (m+1)) (3*i+2)) := by
  rw [equal _ _ (fun i _ => Relay.live m i)]
  exact retainedPair (Relay.forever m i)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
