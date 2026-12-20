import Rule30.TrackSpoolQuotientFieldChain
import Rule30.TrackSpoolQuotientFieldLink

/-!
Every completed transfer has a one-cell causal test on the very next
gate. The test changes its low operand, leaves its high operand intact
and changes its result exactly when the generated decision is high.
-/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open Channel (flipAt)
open HiddenTile.Fir (view)
open HiddenFollow.Phase.Tap (plane)
open Ruler (frame)

def loc (n d : Nat) := site n d-1+↑(leave slots n d)
def test (x : Row) (n d : Nat) := flipAt (run x (leave slots n d)) (loc n d)
def thenRun (x : Row) (n d t : Nat) := run (test x n d) (t-leave slots n d)

theorem support (x : Row) (n d : Nat) (r : Int) :
    test x n d r≠run x (leave slots n d) r ↔ r=loc n d := by
  by_cases e : r=loc n d <;> simp [test,flipAt,e]

theorem read (x : Row) (n d : Nat) :
    run x (leave slots n d) (loc n d)=out x n d := rfl

def edit (x : Row) (n d : Nat) :=
  flipAt (frame x (leave slots n d)) (site n d-1)

theorem same (x : Row) (n d : Nat) :
    edit x n d=view (test x n d) (↑(leave slots n d)) := by
  funext r
  rw [edit,flipAt,frame,view,test,flipAt,loc,Int.add_comm (↑(leave slots n d)) r]
  by_cases e : r=site n d-1 <;> simp [e]

theorem after (x : Row) (n d t : Nat) (l : leave slots n d≤t) (j : Int) :
    thenRun x n d t (j+↑t)=frame (edit x n d) (t-leave slots n d) j := by
  rw [same,plane,view,frame,thenRun]
  congr 1
  omega

variable {x : Row} {n : Nat} {b : Bool}

theorem use (h : Equipped x n b) (d : Nat) :
    let t := enter slots n (d+1)
    let j := site n (d+1)+↑t
    let k := leave slots n (d+1)
    thenRun x n d t j=(!low x n (d+1)) ∧
    thenRun x n d t (j-1)=data x n (d+1) ∧
    thenRun x n d k (loc n (d+1))=(out x n (d+1) ^^ b) := by
  have a (r : Int) (l : r>site n d-1) :
      edit x n d r=frame x (leave slots n d) r := by
    rw [edit,flipAt,if_neg (by omega)]
  have lowEdit : edit x n d (site n d-1)=(!out x n d) := by
    rw [edit,flipAt,if_pos rfl,out]
  have highEdit :
      edit x n d (site n d-1-1)=frame x (leave slots n d) (site n d-1-1) := by
    rw [edit,flipAt,if_neg (by omega)]
  obtain ⟨p,q,r⟩ := two h a
  obtain ⟨e,g⟩ := forward h d
  rw [lowEdit,←e] at p
  rw [highEdit,←g] at q
  rw [highEdit,lowEdit,←g,←e,←Ruler.add] at r
  have l := (ordered slots n d).2.2
  have v := (ordered slots n (d+1)).2.1
  dsimp only
  rw [show site n (d+1)+↑(enter slots n (d+1))-1=site n (d+1)-1+↑(enter slots n (d+1)) by omega,
    after _ _ _ _ (by omega),after _ _ _ _ (by omega),loc,after _ _ _ _ (by omega),
    nextRay,operation h (d+1),
    show leave slots n (d+1)-leave slots n d=transfer slots n d+activeTime slots n (d+1) by
      unfold transfer activeTime;omega,r]
  exact ⟨p,q,(show ∀a b c : Bool,(a ^^ (b && !c))=(a ^^ (b && c) ^^ b) by decide) _ _ _⟩

theorem linked (w : Tape) :
    let x := Divide.program w
    let n := Link.slots w.length
    let b := Divide.flag w
    Uses x n b ∧
    ∀d,thenRun x n d (leave slots n (d+1)) (loc n (d+1))≠out x n (d+1) ↔ b=true := by
  have h := source 0 (Link.script w)
  rw [Link.size,Divide.computed] at h
  refine ⟨run_chain h,fun d => ?_⟩
  unfold Divide.program
  rw [(use h d).2.2]
  exact (show ∀a b : Bool,(a ^^ b)≠a ↔ b=true by decide) _ _

end Rule30.TrackSpool.Quotient.Field.Chain
