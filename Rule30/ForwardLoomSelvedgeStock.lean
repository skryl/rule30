import Rule30.ForwardLoomSelvedgeLine

/-! The periodic western tail has one phase across all lengths,
control sequences and initial register values. -/
namespace Rule30.ForwardLoom.Selvedge
open HiddenTile.Holly (Phase data)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Fir (view view_run)
open Rotor.Front.Pair.Compass (stock bit recover_left)
open Ruler (frame)

def background (j : Int) := stock 0 (j+16)
def margin (n : Nat) : Int := 802+25*↑(endTime n)

theorem cycle (j : Int) : background (j-101)=background j := by
  unfold background stock;apply bit.same;omega

theorem budget (n : Nat) : margin n≤25*12287*↑n+6167777 := by
  have a := padding n
  unfold margin endTime period duration count
  omega

variable {x : Row} {f : Feed} {i : Phase} {n : Nat}

theorem Ready.phase (g : Ready x f i n) (j : Int) (b : j< -802) :
    run x (endTime n) j=stock 66 (j-shift (clocks n)) := by
  have h := g.end.trigger.1 (j-shift (clocks n)) (by
    have := (padding n).1;unfold shift;omega)
  have z : j-shift (clocks n)< -24 := by
    have := (padding n).1;unfold shift;omega
  rwa [view,orbit,←run_add,show shift (clocks n)+(j-shift (clocks n))=j by omega,low,
    if_pos z] at h

theorem Ready.west (g : Ready x f i n) (j : Int) (b : j< -margin n) :
    x j=background j := by
  have a := (padding n).2.2
  have e := recover_left (view x (-16)) (endTime n) (-802+16-↑(endTime n))
  have z : ∀i : Int,i< -802+16-↑(endTime n) →
      frame (view x (-16)) (endTime n) i=stock (endTime n) i := by
    intro i l
    rw [frame,view_run,view,g.phase _ (by omega),stock,stock]
    apply bit.same
    unfold shift endTime period duration
    omega
  have u := e z (j+16) (by unfold margin at b;omega)
  rwa [view,show (-16:Int)+(j+16)=j by omega] at u

theorem east (f : Feed) (i : Phase) (n : Nat) (j : Int) (q : 11≤j) :
    board f i n j=false := by
  have h : data i >>> 11=0 := (show ∀k : Phase,data k >>> 11=0 by decide) _
  rw [board,place,if_neg (by omega),
    show j.toNat=11+(j.toNat-11) by omega,←Nat.testBit_shiftRight,h]
  simp

theorem common (f : Feed) (i : Phase) (n : Nat) :
    (∀j : Int,j< -margin n → board f i n j=background j) ∧
    (∀j : Int,11≤j → board f i n j=false) := ⟨(initial _ _ _).west,east _ _ _⟩

end Rule30.ForwardLoom.Selvedge
