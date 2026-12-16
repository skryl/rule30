import Rule30.ForwardLoomBraidTwin110Turn

/-! Independent physical substitutions for all three inputs, including
both data cells of the incoming station. The ordinary run is the case
without substitutions. -/
namespace Rule30.ForwardLoom.Braid.Twin110
open Routing.Op (LeftEq)
open Chain110 (unchanged middle)
open Scan (rule110)

def next (x : Row) := view (run x 32) (-19)
def altered (x : Row) (u : Data) (w : Bool) :=
  view (run (edit (run (pins x u) 20) (-6) w) 12) (-19)

theorem editAt (x : Row) (i j : Int) (v : Bool) :
    edit (view x i) j v=view (edit x (i+j) v) i := by
  funext r
  simp only [view,edit]
  split <;> split <;> first | rfl | omega

theorem combine (x : Row) (u : Data) (w : Bool) :
    viaC (view (run (pins x u) 13) (-10)) w=altered x u w := by
  funext i
  rw [viaC,view_run,←run_add,editAt,view_run,view,view,altered,view]
  congr 1
  omega

variable {x y : Row} {s : Data} {m : Mode} {c : Bool}

theorem substitute (l : LeftEq x (instruction m c y)) (h : Holds x s)
    (u : Data) (w : Bool) :
    (x 11,x 7)=s ∧ run (pins x u) 20 (-6)=c ∧
    LeftEq (altered x u w) y ∧ Holds (altered x u w) (turn m u w) := by
  have p : LeftEq (pins x u) ((middle true).load ((last m c).load y)) := by
    intro i t
    rw [pins,edit,if_neg (by omega),edit,if_neg (by omega)]
    exact l i t
  obtain ⟨k,g⟩ := admit p (h.set u)
  obtain ⟨z,f,r⟩ := finish (s:=u) k g w
  rw [combine] at f r
  rw [view_run,view,←run_add] at z
  exact ⟨h.read,z,f,r⟩

theorem ordinary (l : LeftEq x (instruction m c y)) (h : Holds x s) :
    (x 11,x 7)=s ∧ run x 20 (-6)=c ∧ LeftEq (next x) y ∧ Holds (next x) (turn m s c) := by
  obtain ⟨a,b,f,g⟩ := substitute l h s c
  have t : pins x s=x := by
    rw [pins,unchanged (show x 11=s.1 from congrArg Prod.fst a),
      unchanged (show x 7=s.2 from congrArg Prod.snd a)]
  rw [t] at b
  have u : altered x s c=next x := by
    rw [altered,t,unchanged b,←run_add]
    rfl
  rw [u] at f g
  exact ⟨a,b,f,g⟩

theorem cells (l : LeftEq x (instruction m c y)) (h : Holds x s) (u v w : Bool) :
    let z := run (edit (run (pins x (u,v)) 20) (-6) w) 12
    (z (-8),z (-12))=(rule110 u v w,m.eval v w) :=
  (substitute l h (u,v) w).2.2.2.read

end Rule30.ForwardLoom.Braid.Twin110
