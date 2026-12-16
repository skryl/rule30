import Rule30.TagRelayApexSelvedgeCode

/-!
A multiple of 101 extra spins can lengthen the final read, without
changing the absolute phase of either exterior. This is useful when
a detector needs a longer sample window than an ordinary read allows.
-/
namespace Rule30.TagRelay.Apex.Selvedge.Wide
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed)
open HiddenTile.Fir (view view_run)
open Rotor.Front.Pair.Compass (stock bit recover_left)
open ForwardLoom.Selvedge (background)
open Ruler (frame)
set_option Elab.async false

def adjust (r : Nat) (cs : List Command) := 101*r+Selvedge.adjust cs
def supplyRow (r : Nat) (cs : List Command) := Sequence.lay cs (finish (adjust r cs))
def board (r : Nat) (cs : List Command) (i : Nibble) := place (supplyRow r cs) i
def Installed (x : Row) (r : Nat) (cs : List Command) (i : Nibble) :=
  Ready x (supplyRow r cs) i
def landing (r : Nat) (cs : List Command) := Sequence.size cs+offset (adjust r cs)
def endTime (r : Nat) (cs : List Command) := landing r cs+662
def margin (r : Nat) (cs : List Command) := 3966+25*landing r cs

variable {cs : List Command} {x : Row} {i : Nibble} {r : Nat}

theorem initial (r : Nat) (cs : List Command) (i : Nibble) : Installed (board r cs i) r cs i :=
  placed _ _

theorem aligned (r : Nat) (cs : List Command) :
    adjust r cs≤101*r+100 ∧ landing r cs%101=25 ∧ endTime r cs%101=81 ∧
    margin r cs%101=46 := by
  have e := Selvedge.aligned cs
  unfold margin endTime landing adjust
  unfold Selvedge.landing at e
  unfold offset at *
  omega

theorem budget (r : Nat) (cs : List Command) :
    endTime r cs≤Sequence.size cs+25964+8686*r ∧
    margin r cs≤25*Sequence.size cs+636516+217150*r := by
  have e := (aligned r cs).1
  unfold margin endTime landing offset
  omega

theorem Installed.final (g : Installed x r cs i) :
    Ready (run x (Sequence.size cs)) (finish (adjust r cs)) (Sequence.eval cs i) :=
  Sequence.send (cs:=cs) g

theorem Installed.landed (g : Installed x r cs i) :
    Ready (view (run x (landing r cs)) 1) Fixed.lower
      (turn (adjust r cs) (Sequence.eval cs i)) := by
  rw [landing,run_add]
  exact release g.final

theorem Installed.last (g : Installed x r cs i) (t : Nat) :
    run x (landing r cs+t) sensor=quiet t := by
  rw [landing,Nat.add_assoc,run_add]
  exact Selvedge.last g.final _

theorem Installed.steady (g : Installed x r cs i) (t : Nat) (j : Int) (l : j≤sensor) :
    run x (endTime r cs+t) j=bit (111+j+10*↑(endTime r cs+t:Nat)) := by
  have a := (aligned r cs).2.2.1
  have e := far g.landed t (j-1) (by unfold sensor at l;omega)
  rw [view_run,view,←run_add,show (1:Int)+(j-1)=j by omega,←Nat.add_assoc,←endTime,stock] at e
  rw [e]
  exact bit.same (by omega)

theorem Installed.west (g : Installed x r cs i) (j : Int) (l : j< -↑(margin r cs)) :
    x j=background j := by
  have a := (aligned r cs).2.1
  have e := recover_left (view x (-16)) (landing r cs) (-3966+16-↑(landing r cs))
  have z : ∀k : Int,k< -3966+16-↑(landing r cs) →
      frame (view x (-16)) (landing r cs) k=stock (landing r cs) k := by
    intro k h
    have d := g.landed.base (-16+(k+↑(landing r cs))-1) (by omega)
    rw [view,show (1:Int)+(-16+(k+↑(landing r cs))-1)= -16+(k+↑(landing r cs)) by omega,
      Fixed.lower,if_pos (by omega)] at d
    rw [frame,view_run,view,d,stock,stock]
    exact bit.same (by omega)
  have v := e z (j+16) (by unfold margin at l;omega)
  rwa [view,show (-16:Int)+(j+16)=j by omega] at v

theorem east (r : Nat) (cs : List Command) (i : Nibble) (j : Int) (l : 38≤j) :
    board r cs i j=false := by
  have e := Selvedge.east cs i j l
  rw [board,place,if_neg (by omega)]
  rwa [Selvedge.board,place,if_neg (by omega)] at e

theorem common (r : Nat) (cs : List Command) (i : Nibble) :
    (∀j : Int,j< -↑(margin r cs) → board r cs i j=background j) ∧
    (∀j : Int,38≤j → board r cs i j=false) := ⟨(initial _ _ _).west,east _ _ _⟩

end Rule30.TagRelay.Apex.Selvedge.Wide
