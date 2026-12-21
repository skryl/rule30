import Rule30.BobbinLogicTailPrimeEpochForkGate

/-!
Record command pairs on rays 63 and 64. A finite list can be
placed by a single inverse calculation while fixing a specified
lower prefix at the end. Equality of the two tracks through the
interval suffices to identify every eastern trajectory.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Script
open Rule30.Commands (Op)
open Rule30.Transit.West (previous previous_pair correct)

def pair (x : Row) : Op := (x 63,x 64)
def Active (x : Row) : List Op → Prop
  | [] => True
  | q::qs => pair x=q ∧ Active (ray x 1) qs
def history (x : Row) : Nat → List Op
  | 0 => []
  | n+1 => pair x :: history (ray x 1) n
def build : List Op → Row → Row
  | [], y => y
  | q::qs, y => previous (build qs y) 63 q
def Equal (x y : Row) := ∀j : Int,65≤j → x j=y j

variable {x y : Row} {qs rs : List Op} {n : Nat}

theorem history.length (x : Row) (n : Nat) : (history x n).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [history,List.length_cons,ih]

theorem history.active (h : Agree 64 x y) (n : Nat) : Active x (history y n) := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    rw [history,Active]
    exact ⟨by rw [pair,pair,h _ (by decide),h _ (by decide)],ih (h.after 1)⟩

theorem issue (h : Agree 64 x (build qs y)) :
    Active x qs ∧ Agree 64 (ray x qs.length) y := by
  induction qs generalizing x with
  | nil => rw [List.length_nil,Transit.Wake.start];exact ⟨trivial,h⟩
  | cons q qs ih =>
    rw [build] at h
    have u : Agree 64 (ray x 1) (build qs y) :=
      fun j l => (h.after 1 _ l).trans (correct _ 63 q j l)
    obtain ⟨a,b⟩ := ih u
    rw [Active,List.length_cons,Nat.add_comm,Carrier.add]
    exact ⟨⟨by rw [pair,h _ (by decide),h _ (by decide)];exact previous_pair _ 63 q,a⟩,b⟩

theorem Active.split (h : Active x (qs++rs)) :
    Active x qs ∧ Active (ray x qs.length) rs := by
  induction qs generalizing x with
  | nil => rw [List.length_nil,Transit.Wake.start];exact ⟨trivial,h⟩
  | cons q qs ih =>
    rw [List.cons_append,Active] at h
    obtain ⟨a,b⟩ := ih h.2
    rw [Active,List.length_cons,Nat.add_comm,Carrier.add]
    exact ⟨⟨h.1,a⟩,b⟩

theorem Equal.step (h : Equal x y) (e : pair x=pair y) : Equal (ray x 1) (ray y 1) := by
  have a : ∀j : Int,63≤j → x j=y j := by
    intro j l
    rcases show j=63 ∨ j=64 ∨ 65≤j by omega with rfl|rfl|k
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
    exact h j k
  intro j l
  rw [Carrier.advance,Carrier.advance,Transit.Wake.start,Transit.Wake.start,
    a _ (by omega),a _ (by omega),a _ (by omega)]

theorem Equal.follow (h : Equal x y) (f : Active x qs) (g : Active y qs)
    (l : n≤qs.length) : Equal (ray x n) (ray y n) := by
  induction n generalizing x y qs with
  | zero => rw [Transit.Wake.start,Transit.Wake.start];exact h
  | succ n ih =>
    cases qs with
    | nil => cases l
    | cons q qs =>
      rw [Active] at f g
      rw [Nat.add_comm,Carrier.add,Carrier.add y 1]
      exact ih (h.step (f.1.trans g.1.symm)) f.2 g.2 (Nat.le_of_succ_le_succ l)

end Script
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
