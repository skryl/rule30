import Rule30.DiamondSubtract

/-!
One initial site, or one post-write site at an arbitrarily late
instruction, controls an unbounded collection of later writes.
Any finite selection from the indicated infinite list can be
observed at one common tick, after a single change.
-/
namespace Rule30.Diamond
open Diagonal.Packets
open Ground (right)

theorem marked_value (k i : Nat) (v : Bool) :
    eval (marked k v) true i=(if i≤k then true else v) := by
  induction i with
  | zero => simp [eval]
  | succ i ih =>
    rw [eval,ih,marked,alter]
    by_cases eq : i=k
    · subst i
      rw [if_pos rfl,if_pos (Nat.le_refl _),if_neg (by omega)]
      cases v <;> rfl
    rw [if_neg eq]
    by_cases lt : i<k
    · rw [if_pos (by omega),if_pos (by omega)];rfl
    rw [if_neg (by omega),if_neg (by omega)]
    cases v <;> rfl

theorem fan (k : Nat) (v : Bool) (m : Nat) {n i : Nat} (le : i≤n) :
    let r := seed (marked k v) true
    let t := date n m
    let j := ray (slot i)
    right r (t+47) (j-1)=(if slot i=k then !v else false) ∧
    right r (t+48) (j-1)=(if slot i<k then true else v) ∧
    right r (t+109) (j-89)=(if slot i=k then !v else false) := by
  intro r t j
  have a := timed (marked k v) true m le
  rw [marked_value] at a
  refine ⟨a.oldHigh.trans ?_,a.command.trans ?_,a.target.trans ?_⟩
  all_goals
    simp only [marked,alter]
    by_cases h : slot i=k
    · rw [h]
      cases v <;> simp [updated,rewrite]
    by_cases lt : slot i<k
    · have e : slot i≤k := by omega
      cases v <;> simp [h,lt,e,constant,idle,updated,rewrite]
    have e : ¬slot i≤k := by omega
    cases v <;> simp [h,lt,e,constant,idle,updated,rewrite]

theorem physical_fan (k : Nat) (v : Bool) (m : Nat) {n i : Nat} (start : k≤slot n)
    (le : i≤n) :
    let t := date n m
    run (high_trial k v) (t-clock k) (ray (slot i)-1+↑(t+48:Nat))=
      (if slot i<k then true else v) := by
  intro t
  have lt : clock k≤t := by unfold t date clock;omega
  rw [← single,← run_add,show clock k+48+(t-clock k)=t+48 by omega]
  exact (fan k v m le).2.1

end Rule30.Diamond
