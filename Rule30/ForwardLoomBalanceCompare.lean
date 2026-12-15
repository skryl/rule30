import Rule30.ForwardLoomBalanceRecord

/-! Independent counts and the one-site intervention at the
second physical test. -/
namespace Rule30.ForwardLoom.Balance
open Weave (Script score)
open Scale (detector pin stop)

def exchange (x : Row) : Row := fun i => if i=612 then !(x i) else x i

theorem intervention {x : Row} {w : Script} {s : Bool} {k : Nat}
    (h : Setup x w k) (e : x (pin w)=s) (g : k≤score w s) (t : Nat) :
    detector.fires (run (exchange (run x (stop w k+612))) t) ↔
      t=612 ∧ score w s=k := by
  have a : Open (exchange (run x (stop w k+612))) := by
    intro i l
    rw [exchange,if_neg (by omega)]
    exact h.passed e g i l
  rw [a.exact,exchange,if_pos rfl,Bool.not_eq_true',←Bool.not_eq_true,h.edge e g]
  omega

def compare (u v : List Bool) (s : Bool) :=
  board (Scale.source (pin (Scale.compare u v)) s) (Scale.compare u v) v.length

theorem unequal (u v : List Bool) (s : Bool) :
    detector.eventually (compare u v s) ↔ u.count s≠v.count s := by
  rw [compare,result,Scale.source,if_pos rfl,Scale.score_compare,←Scale.counts v s]
  omega

theorem onlyPin (u v : List Bool) (i : Int) :
    compare u v false i≠compare u v true i ↔ i=pin (Scale.compare u v) := by
  by_cases h : i<pin (Scale.compare u v)
  · rw [compare,compare,below _ (Scale.source (pin (Scale.compare u v)) true) _ _ h]
    simp [Int.ne_of_lt h]
  rw [compare,compare,above _ _ _ (by omega),above _ _ _ (by omega),Scale.source,Scale.source]
  by_cases e : i=pin (Scale.compare u v) <;> simp [e]

end Rule30.ForwardLoom.Balance
