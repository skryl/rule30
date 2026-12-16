import Rule30.TagRelayApexSelvedge
import Rule30.ForwardLoomSelvedgeTrim

/-!
All finite programs start with the same phase of the period-101
Selvedge background, independent of their durations. After the last
read, this stock again governs the entire western half-line through
the sensor. A finite overlap test permits shortening the patch.
-/
namespace Rule30.TagRelay.Apex.Selvedge
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed code)
open HiddenTile.Fir (view view_run)
open Rotor.Front.Pair.Compass (stock bit recover_left)
open ForwardLoom.Selvedge (background)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (cancel)
open Ruler (frame)
set_option Elab.async false

def adjust (cs : List Command) := clocks (Sequence.size cs)
def supplyRow (cs : List Command) := Sequence.lay cs (finish (adjust cs))
def board (cs : List Command) (i : Nibble) := place (supplyRow cs) i
def Installed (x : Row) (cs : List Command) (i : Nibble) := Ready x (supplyRow cs) i
def landing (cs : List Command) := Sequence.size cs+offset (adjust cs)
def endTime (cs : List Command) := landing cs+662
def margin (cs : List Command) := 3966+25*landing cs

variable {cs : List Command} {x : Row} {i : Nibble} {b : Int}

theorem initial (cs : List Command) (i : Nibble) : Installed (board cs i) cs i :=
  placed _ _

theorem aligned (cs : List Command) :
    adjust cs≤100 ∧ landing cs%101=25 ∧ endTime cs%101=81 ∧ margin cs%101=46 := by
  have e := padding (Sequence.size cs)
  unfold margin endTime landing adjust
  omega

theorem budget (cs : List Command) :
    endTime cs≤Sequence.size cs+25964 ∧ margin cs≤25*Sequence.size cs+636516 := by
  have e := (aligned cs).1
  unfold margin endTime landing offset
  omega

theorem Installed.final (g : Installed x cs i) :
    Ready (run x (Sequence.size cs)) (finish (clocks (Sequence.size cs))) (Sequence.eval cs i) :=
  Sequence.send (cs:=cs) g

theorem Installed.landed (g : Installed x cs i) :
    Ready (view (run x (landing cs)) 1) Fixed.lower (turn (adjust cs) (Sequence.eval cs i)) := by
  rw [landing,run_add]
  exact release g.final

theorem Installed.last (g : Installed x cs i) (t : Nat) :
    run x (landing cs+t) sensor=quiet t := by
  rw [landing,Nat.add_assoc,run_add]
  exact Selvedge.last g.final _

theorem Installed.steady (g : Installed x cs i) (t : Nat) (j : Int) (l : j≤sensor) :
    run x (endTime cs+t) j=bit (111+j+10*↑(endTime cs+t:Nat)) := by
  have a := (aligned cs).2.2.1
  have e := far g.landed t (j-1) (by unfold sensor at l;omega)
  rw [view_run,view,←run_add,show (1:Int)+(j-1)=j by omega,←Nat.add_assoc,←endTime,stock] at e
  rw [e]
  exact bit.same (by omega)

theorem Installed.phase (g : Installed x cs i) (j : Int) (l : j< -3966) :
    run x (landing cs) j=stock 61 (j-1) := by
  have e := g.landed.base (j-1) (by omega)
  rwa [view,show (1:Int)+(j-1)=j by omega,Fixed.lower,if_pos (by omega)] at e

theorem Installed.west (g : Installed x cs i) (j : Int) (l : j< -↑(margin cs)) :
    x j=background j := by
  have a := (aligned cs).2.1
  have e := recover_left (view x (-16)) (landing cs) (-3966+16-↑(landing cs))
  have z : ∀k : Int,k< -3966+16-↑(landing cs) →
      frame (view x (-16)) (landing cs) k=stock (landing cs) k := by
    intro k h
    rw [frame,view_run,view,g.phase _ (by omega),stock,stock]
    exact bit.same (by omega)
  have v := e z (j+16) (by unfold margin at l;omega)
  rwa [view,show (-16:Int)+(j+16)=j by omega] at v

theorem Installed.shared (g : Installed x cs i) (j : Int) (l : j+↑(landing cs)< -3966) :
    right x (landing cs) j=right background (landing cs) j := by
  have a := (aligned cs).2.1
  rw [ForwardLoom.Selvedge.steady,right,g.phase _ l,stock,stock]
  exact bit.same (by omega)

theorem Installed.trim (g : Installed x cs i) (l : b+↑(landing cs)≤ -3966)
    (h : ∀j,b≤j → j<b+2*↑(landing cs) → x j=background j)
    (j : Int) (u : j<b+2*↑(landing cs)) : x j=background j := by
  by_cases q : b≤j
  · exact h j q u
  have z (k : Nat) : x (b-1-k)=background (b-1-k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      apply cancel _ (g.shared _ (by omega))
      intro r a d
      by_cases v : r≤k
      · rw [show b-1-↑k+↑r=b-1-↑(k-r:Nat) by omega]
        exact ih _ (by omega)
      exact h _ (by omega) (by omega)
  have a := z (b-1-j).toNat
  rwa [show b-1-↑(b-1-j).toNat=j by omega] at a

theorem east (cs : List Command) (i : Nibble) (j : Int) (l : 38≤j) :
    board cs i j=false := by
  have h : code i >>> 38=0 := (show ∀k : Nibble,code k >>> 38=0 by decide) _
  rw [board,place,if_neg (by omega),
    show j.toNat=38+(j.toNat-38) by omega,←Nat.testBit_shiftRight,h]
  simp

theorem common (cs : List Command) (i : Nibble) :
    (∀j : Int,j< -↑(margin cs) → board cs i j=background j) ∧
    (∀j : Int,38≤j → board cs i j=false) := ⟨(initial _ _).west,east _ _⟩

end Rule30.TagRelay.Apex.Selvedge
