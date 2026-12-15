import Rule30.CompassGrowthCounterSealVisit

/-!
Feed a late test into a second gate one ordinary tick later.
The first gate is the right input. The left and center are two
reserved sites below every register ray. An independent Boolean
inhibit may be placed at the center. No value of the first gate
is read by the reservation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Ruler (frame)

def reserve (x : Row) (t : Nat) (r : Int) (v : Bool) :=
  replace x r (x r ^^ (frame x t r ^^ v))

theorem upper (x : Row) (t : Nat) (r : Int) (v : Bool) :
    ∀ i>r,reserve x t r v i=x i := by
  intro i hi
  rw [reserve,replace,if_neg (by omega)]

theorem reserved (x : Row) (t : Nat) (r : Int) (v : Bool) :
    frame (reserve x t r v) t r=v := by
  by_cases e : frame x t r=v
  · have d : reserve x t r v=x := by
      funext i
      rw [reserve,replace]
      split
      · rename_i g;rw [g,e];simp
      rfl
    rw [d,e]
  have d : Rightmost (reserve x t r v) x r := by
    refine ⟨?_,upper _ _ _ _⟩
    rw [reserve,replace,if_pos rfl]
    exact (show ∀ a b c : Bool, b≠c → (a ^^ (b ^^ c))≠a by decide) _ _ _ e
  exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ (Ruler.front d t).1 e

namespace Board
variable (b : Board) (v : Bool)

def bank := reserve (reserve b.x b.delay (-↑b.depth-1) v) b.delay (-↑b.depth-2) false

theorem untouched : ∀ i≥-↑b.depth,b.bank v i=b.x i := by
  intro i hi
  rw [bank,upper _ _ _ _ _ (by omega),upper _ _ _ _ _ (by omega)]

def extend : Board where
  x := b.bank v
  start := b.start
  delay := b.delay+1
  depth := b.depth+2
  top := by
    constructor
    · rw [b.untouched v _ (by omega),b.top.1]
    intro i hi
    rw [b.untouched v _ (by omega),b.top.2 i hi]
  young := Nat.le_succ_of_le b.young

theorem placed :
    let z := frame (b.bank v) b.delay
    z (-↑b.depth-2)=false ∧ z (-↑b.depth-1)=v ∧
      ∀ i≥-↑b.depth,z i=frame b.x b.delay i := by
  refine ⟨reserved _ _ _ _,?_,Ruler.same (b.untouched v) b.delay⟩
  let x := reserve b.x b.delay (-↑b.depth-1) v
  have a : ∀ i≥-(b.depth:Int)-1,b.bank v i=x i :=
    fun _ h => upper _ _ _ _ _ (by omega)
  exact (Ruler.same a b.delay _ (Int.le_refl _)).trans (reserved _ _ _ _)

def result := frame b.x b.delay (-↑b.depth)

theorem inherited (t : Nat) :
    ∀ i≥-↑b.depth,(b.extend v).onRay t i=frame b.x t i := by
  intro i hi
  rw [(b.extend v).preserved t _ (by change -↑(b.depth+2:Nat)≤i;omega)]
  exact Ruler.same (b.untouched v) t i hi

theorem socket :
    let y := b.extend v
    let z := run y.seed b.delay
    z (y.target-1)=false ∧ z y.target=v ∧ z (y.target+1)=b.result := by
  let y := b.extend v
  have g (i : Int) (l : -↑b.depth-2≤i) :
      run y.seed b.delay (y.target+↑b.depth+1+i)=frame (b.bank v) b.delay i := by
    have h := y.preserved b.delay i (by change -↑(b.depth+2:Nat)≤i;omega)
    have e : y.offset+↑b.delay=y.target+↑b.depth+1 := by
      rw [offset,edge]
      change y.target+↑(b.depth+2:Nat)-↑(b.delay+1:Nat)+↑b.delay=_
      omega
    rw [onRay,PhaseReader.atSite,e] at h
    exact h
  obtain ⟨l,r,h⟩ := b.placed v
  have a := (g _ (Int.le_refl _)).trans l
  have c := (g _ (by omega)).trans r
  have d := (g _ (by omega)).trans (h _ (Int.le_refl _))
  rw [show y.target+↑b.depth+1+(-↑b.depth-2)=y.target-1 by omega] at a
  rw [show y.target+↑b.depth+1+(-↑b.depth-1)=y.target by omega] at c
  rw [show y.target+↑b.depth+1+ -↑b.depth=y.target+1 by omega] at d
  exact ⟨a,c,d⟩

theorem linked : (b.extend v).result=(v || b.result) := by
  let y := b.extend v
  have a : y.result=run y.seed (b.delay+1) y.target := by
    change y.result=run y.seed y.delay y.target
    rw [y.restored.1,y.received];rfl
  obtain ⟨l,c,r⟩ := b.socket v
  rw [show (b.extend v)=y from rfl,a,run,step]
  change localRule (run (b.extend v).seed b.delay ((b.extend v).target-1))
    (run (b.extend v).seed b.delay (b.extend v).target)
    (run (b.extend v).seed b.delay ((b.extend v).target+1))=_
  rw [l,c,r];simp [localRule]

theorem event : Stop.detector.eventually (b.extend v).seed ↔
    v=false ∧ Stop.detector.eventually b.seed := by
  rw [(b.extend v).exact,b.exact]
  change (b.extend v).result=false ↔ v=false ∧ b.result=false
  rw [b.linked,Bool.or_eq_false_iff]

theorem intervention (q : Bool) :
    let y := b.extend false
    let z := replace (run y.seed b.delay) (y.target+1) q
    run z 1 y.target=q ∧ (Stop.detector.eventually z ↔ q=false) := by
  obtain ⟨l,c,_⟩ := b.socket false
  exact (b.extend false).contact rfl l c q

end Board
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
