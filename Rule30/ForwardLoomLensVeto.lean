import Rule30.ForwardLoomLensReport

/-! At the strobe the entire raw parser is characterized,
with no address restriction. -/
namespace Rule30.SparseTag.Ratio.Lens
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open ForwardLoom.Scale (detector)

variable (n : Nat) (b : Bool)

theorem miss (j : Nat) (s : Bool) (v : Bits) :
    let c := clock n false
    c.parse (c.row (age n)) j (s::v)=false := by
  have h : raw n false≠raw n true := by
    intro e
    have x := (source n true).mpr rfl
    rw [←e] at x
    exact Bool.false_ne_true ((source n false).mp x)
  exact Strike.mismatched (c:=clock n false)
    (x:=Depth.line (2*(n+1)) (2*(n+1)) false)
    (y:=Depth.line (3*(n+1)) (n+1) false)
    ((length n false).trans (length n true).symm) h rfl (arrival n)
    (Nat.le_trans (Nat.le_of_eq (length n false)) (lower n).1) j s v

theorem hit (j : Nat) (v : Bits) :
    let c := clock n true
    c.parse (c.row (age n)) j v=true ↔ j=address n ∧ v=payload n :=
  (clock n true).parsed (n:=age n) (arrival n) j v

theorem matched :
    let c := clock n b
    c.Mark program.size 3 (c.row (age n)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((miss n j true v).symm.trans g))
    intro h;cases h
  apply iff_of_true _ rfl
  have g := (Focus.Path.reaches (p:=program) (path n).live).1
  refine ⟨address n,[false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
    Depth.group ((half n+1)/2)),congrArg Fin.val (g.symm.trans (marked n).1),?_⟩
  exact (hit n _ _).mpr ⟨rfl,rfl⟩

open ForwardLoom.Balance (Station)

def altered : Row := fun i => edit n b (i+↑(station n).ticks)

theorem rightmost :
    Rightmost (altered n b) ((clock n b).row (age n)) ((clock n b).tap (address n+1)) := by
  have h (i : Int) : (clock n b).row (age n) i=
      run (start n b) (station n).ticks (i+↑(station n).ticks) := by
    rw [Clock.row,Ruler.frame,(actual n b).1,period,←duration]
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

theorem markedVeto :
    let c := clock n true
    let s := station n
    let w := raw n true
    let i := index n
    let x := Focus.Path.state program w i
    atTime n true i=s.ticks ∧ Couple.Path target w i ∧ Mark x ∧
    c.parse (c.row (age n)) (3*i) x.tape=true ∧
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

end Rule30.SparseTag.Ratio.Lens
