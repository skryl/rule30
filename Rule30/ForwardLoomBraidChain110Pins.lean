import Rule30.ForwardLoomBraidChain110Turn

/-! Any combination of three physical input replacements gives the
Rule 110 answer for the replacement values. Later controls still
work. The ordinary orbit is the case with no replacements. -/
namespace Rule30.ForwardLoom.Braid.Chain110
open Routing.Op (LeftEq)
open Scan (rule110)

def next (x : Row) := view (run x 26) (-17)
def twoPins (x : Row) (u v : Bool) := edit (run (edit x 11 u) 9) 1 v
def altered (x : Row) (u v w : Bool) :=
  view (run (edit (run (twoPins x u v) 12) (-9) w) 5) (-17)

theorem combine (x : Row) (u v w : Bool) :
    viaC (viaB (edit x 11 u) v) w=altered x u v w := by
  funext i
  rw [viaC,viaB,view_run,←run_add,Cascade.editView,view_run,view,view,altered,twoPins,view]
  congr 1
  omega

variable {x y : Row} {a b c : Bool}

theorem substitute (l : LeftEq x (instruction b c y)) (h : Holds x a) (u v w : Bool) :
    x 11=a ∧ run (edit x 11 u) 9 1=b ∧ run (twoPins x u v) 12 (-9)=c ∧
    LeftEq (altered x u v w) y ∧ Holds (altered x u v w) (rule110 u v w) := by
  have m : LeftEq (edit x 11 u) ((middle b).load ((last c).load y)) := by
    intro i t
    rw [edit,if_neg (by omega)]
    exact l i t
  obtain ⟨d,k,g⟩ := admit m (h.set u) v
  obtain ⟨p,f,z⟩ := finish k g w
  rw [combine] at f z
  rw [viaB,view_run,view,←run_add] at p
  exact ⟨h.pin,d,p,f,z⟩

theorem unchanged {z : Row} {j : Int} {v : Bool} (h : z j=v) : edit z j v=z := by
  funext i
  rw [edit]
  split
  · rename_i a
    subst i
    exact h.symm
  rfl

theorem ordinary (l : LeftEq x (instruction b c y)) (h : Holds x a) :
    x 11=a ∧ run x 9 1=b ∧ run x 21 (-9)=c ∧ LeftEq (next x) y ∧
      Holds (next x) (rule110 a b c) := by
  obtain ⟨m,n,k,f,g⟩ := substitute l h a b c
  rw [unchanged m] at n
  have z : twoPins x a b=run x 9 := by rw [twoPins,unchanged m,unchanged n]
  rw [z,←run_add] at k
  have u : altered x a b c=next x := by
    rw [altered,z,←run_add,unchanged k,←run_add]
    rfl
  rw [u] at f g
  exact ⟨m,n,k,f,g⟩

theorem cell (l : LeftEq x (instruction b c y)) (h : Holds x a) (u v w : Bool) :
    run (edit (run (twoPins x u v) 12) (-9) w) 5 (-6)=rule110 u v w :=
  (substitute l h u v w).2.2.2.2.pin

theorem regenerate (l : LeftEq x (instruction b c y)) (h : Holds x a) :
    LeftEq (next x) y ∧ Holds (next x) (rule110 a b c) := (ordinary l h).2.2.2

end Rule30.ForwardLoom.Braid.Chain110
