import Rule30.WatchRecall

/-!
The same newly written block carries all sixteen truth values at
once, irrespective of which pass count is waiting on the left.
-/
namespace Rule30.Watched.Control.Store.Recall

open Gates (Op result)

def address (g : Op) : Nat :=
  match g.val with
  | 0 => 132
  | 1 => 126
  | 2 => 104
  | 3 => 106
  | 4 => 169
  | 5 => 76
  | 6 => 159
  | 7 => 42
  | 8 => 70
  | 9 => 79
  | 10 => 197
  | 11 => 58
  | 12 => 111
  | 13 => 187
  | 14 => 93
  | _ => 205

theorem positions : ∀ g : Op, 37≤address g ∧ address g≤205 ∧
    ∀ a b : Bool, (archive a b).testBit (address g-2)=result g a b := by decide +kernel

theorem simultaneous (g k : Op) (a b : Bool) :
    seed g a b (address k)=false ∧ run (seed g a b) 300 (address k)=result k a b := by
  obtain ⟨l,_,p⟩ := positions k
  refine ⟨blank _ _ _ _ (by omega),?_⟩
  rw [revisited,show (↑(address k):Int)=2+↑(address k-2) by omega,operand]
  exact p a b

theorem announced (g : Op) (a b : Bool) :
    alarm.eventually (seed g a b) ↔ run (seed g a b) 300 (address g)=true := by
  rw [evaluate,(simultaneous g g a b).2]

end Rule30.Watched.Control.Store.Recall
