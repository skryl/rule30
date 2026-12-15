import Rule30.CyclicScanSimulation

/-! Control experiment on either stored slot. Change a single first
letter after the input has passed. Site −2 changes on arrival, and
site 4 changes six ticks later, leaving both output templates intact.
The deliberately invalid packet has no promised later alarm behavior. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (edit)

theorem shiftEdit (x : Row) (t d : Nat) (l : d≤t) (k : Int) :
    let i := k+↑d-↑t
    let y := edit (run x d) i
    Rightmost (run y (t-d)) (run x t) k := by
  let i := k+↑d-↑t
  have z : Rightmost (edit (run x d) i) (run x d) i :=
    ⟨by simp [edit],fun j h => by rw [edit,if_neg (by omega)]⟩
  have a := z.after (t-d)
  rw [←run_add,Nat.add_sub_of_le l,show i+↑(t-d)=k by unfold i;omega] at a
  exact a

def changed (x : Row) (d t : Nat) := edit (run x d) ((-2:Int)+↑d-↑t)

/-- The counterfactual first cell reaches the stationary logic
and changes the mark without altering any of the six output cells. -/
theorem signal (x : Row) (d t : Nat) (l : d≤t) :
    let y := changed x d t
    Rightmost (run y (t-d)) (run x t) (-2) ∧
    Rightmost (run y (t-d+1)) (run x (t+1)) (-1) ∧
    Rightmost (run y (t-d+6)) (run x (t+6)) 4 := by
  have p := shiftEdit x t d l (-2)
  have q := p.after 6
  rw [←run_add,←run_add] at q
  exact ⟨p,p.next,q⟩

theorem branch {x : Row} {d t : Nat} {a : Bool} (l : d≤t)
    (p : reaction (run x (t+6)) a) (e : Bool) :
    let y := changed x d t
    run y (t-d+6) 4=a ∧
    (∀ j>4, run y (t-d+6) j=run x (t+6) j) ∧
    (output e (run y (t-d+6))=[] ↔ a=true) := by
  have q := (signal x d t l).2.2
  have m := q.1
  rw [p.1] at m
  have z := (show ∀ a b : Bool, a≠(!b) → a=b by decide) _ _ m
  refine ⟨z,q.2,?_⟩
  dsimp only
  rw [output,z]
  cases a <;> cases e <;> simp

theorem switched (u v : Input) (r : Pair) (e : Bool) :
    let w := u++r::v
    let x := board w
    let d := fresh w.length
    let t := time w.length u.length
    let y := changed x d t
    let z := changed x d (t+510)
    Rightmost (run y (t-d)) (run x t) (-2) ∧
    Rightmost (run y (t-d+6)) (run x (t+6)) 4 ∧
    (output e (run y (t-d+6))=[] ↔ r.1=true) ∧
    Rightmost (run z (t+510-d)) (run x (t+510)) (-2) ∧
    Rightmost (run z (t+510-d+6)) (run x (t+510+6)) 4 ∧
    output e (run z (t+510-d+6))≠[] := by
  let w := u++r::v
  let d := fresh w.length
  let t := time w.length u.length
  have l : d≤t := by unfold d t fresh time;omega
  have g : d≤t+510 := by omega
  obtain ⟨a,_,b⟩ := signal (board w) d t l
  obtain ⟨c,_,f⟩ := signal (board w) d (t+510) g
  obtain ⟨p,q⟩ := gate u v r
  exact ⟨a,b,(branch l p e).2.2,c,f,fun h => Bool.noConfusion ((branch g q e).2.2.mp h)⟩

end Rule30.CyclicScan
