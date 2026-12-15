import Rule30.ForwardLoomRatioReport
import Rule30.ForwardLoomRatioReader

/-! Erasing just the true first marked head prevents the
alarm. The other promise supports no nonempty parse at that
tick. Flipping the same pin there creates an alarm. -/
namespace Rule30.SparseTag.Ratio
open ForwardLoom.Scale (detector)
open ForwardLoom.Balance (Station)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (state)

variable (n : Nat) (b : Bool)

def altered : Row := fun i => edit n b (i+↑(station n).ticks)

theorem rightmost :
    Rightmost (altered n b) ((clock n b).row (age n)) ((clock n b).tap (address n+1)) := by
  have h (i : Int) : (clock n b).row (age n) i=
      run (start n b) (station n).ticks (i+↑(station n).ticks) := by
    rw [Clock.row,Ruler.frame,(actual n b).1];rfl
  have a := (actual n b).2.1
  constructor
  · rw [altered,h,a];exact (single n b _).mpr rfl
  intro i hi
  rw [altered,h]
  exact Classical.byContradiction fun e => by have := (single n b _).mp e;omega

theorem noHigh (i : Nat) (v : Bits) :
    (clock n true).parse (altered n true) i (true::v)=false :=
  Clock.erased (c:=clock n true) (n:=age n) (j:=address n)
    (w:=[false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
      Depth.group ((half n+1)/2))) (arrival n) (rightmost n true) i v

theorem trigger (t : Nat) :
    let c := clock n b
    let s := station n
    let high := run c.x s.ticks s.point
    c.tap (3*index n+1)+↑s.ticks=s.point ∧
    (high=true ↔ c.Mark program.size 3 (c.row s.age)) ∧
    run c.x (relay n) 612=high ∧
    (detector.fires (run c.x t) ↔ t=report n ∧ high=true) ∧
    (detector.eventually (edit n b) ↔ high=false) := by
  dsimp only
  rw [(actual n b).1,pin]
  exact ⟨(actual n b).2.1,(matched n b).symm,edge n b,exact n b t,intervention n b⟩

theorem markedVeto :
    let c := clock n true
    let s := station n
    let w := raw n true
    let i := index n
    let x := state program w i
    Record.stamp w i=s.ticks ∧ Couple.Path target w i ∧ Mark x ∧
    c.parse (c.row s.age) (3*i) x.tape=true ∧
    (∀r,edit n true r≠run (start n true) s.ticks r ↔ r=s.point) ∧
    ¬c.Mark program.size 3 (altered n true) ∧
    detector.eventually (start n true) ∧ ¬detector.eventually (edit n true) := by
  refine ⟨onTime n,path n,marked n,?_,single n true,?_,(result n true).mpr rfl,?_⟩
  · rw [generated]
    exact (hit n _ _).mpr ⟨rfl,rfl⟩
  · rintro ⟨j,v,_,g⟩
    rw [noHigh n j v] at g
    cases g
  exact fun h => Bool.false_ne_true ((intervention n true).mp h).symm

end Rule30.SparseTag.Ratio
