import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkFront

/-!
A second input plate selected independently of the first gate. Each intermediate boundary lists a pulse count and its certified marker prefix.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade
open Twin.Stage

def path (b : Bool) := parse (if b then "100001011101000110" else "100011100111010000")

def verify (v : Trace) : Trace → List Bool → Nat → List (Nat × Trace) → Bool
  | u,[b],k,[] => Field.verifies u v b k
  | u,b::w,k,(i,t)::q => decide (i≤k) && Field.verifies u t b i && verify v t w (k-i) q
  | _,_,_,_ => false

theorem checked {u v : Trace} {w : List Bool} {k : Nat} {q : List (Nat × Trace)}
    (h : verify v u w k q=true) : Works u v w k := by
  induction w generalizing u k q with
  | nil => cases q <;> contradiction
  | cons b w ih =>
    cases q with
    | nil =>
      cases w with
      | nil => exact Field.single h
      | cons => contradiction
    | cons c q =>
      cases c with
      | mk i t =>
        rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
        rw [←Nat.add_sub_of_le h.1.1]
        exact Works.follow (Field.single h.1.2) (ih h.2)

private theorem armed0 : Works bridge (Field.register true) (path false) 17 := by
  apply checked (q:=[
    (1,digits "20020200"),
    (1,digits "2021212"),
    (1,digits "1220"),
    (0,digits "20021220002020"),
    (1,digits "200212200020201222"),
    (1,digits "20021220002020122202"),
    (1,digits "2002122000202012220200"),
    (1,digits "2002020122212122220"),
    (1,digits "20212121220121212"),
    (1,digits "20021222120122012212"),
    (2,digits "21201220"),
    (1,digits "2001220122012"),
    (1,digits "200121202020"),
    (1,digits "200212212001212"),
    (1,digits "20020200212212"),
    (1,digits "202121222021212"),
    (1,digits "1220021212212")])
  decide +kernel

private theorem pass0 : Works fence (Field.register true) ([true,false] ++ path false) 18 := by
  apply checked (q:=[
    (1,digits "2002020001220200202020202020202"),
    (1,digits "20212121212020021200212212002"),
    (1,digits "2002122212012202021212212122120"),
    (1,digits "2002020202122001220122012122"),
    (1,digits "20212201212121212221212002"),
    (1,digits "122222021201221201212120"),
    (1,digits "1222220212012200122021212212"),
    (1,digits "1222220212012201222012200212121"),
    (1,digits "1222220212012200122012220122012"),
    (0,digits "2002122000202012222202120122021"),
    (1,digits "2002020122212122201220021212"),
    (1,digits "200202000122020020202020212002"),
    (1,digits "2002020001220122121220202122120"),
    (1,digits "2002020001220122120020212121212"),
    (1,digits "2021212121212121212222021212"),
    (1,digits "2002122212012202021201220122"),
    (1,digits "2002020202122001220002122"),
    (1,digits "2021220121212121222212"),
    (1,digits "122222021201221201212")])
  decide +kernel

private theorem armed1 : Works bridge (Field.register false) (path true) 17 := by
  apply checked (q:=[
    (1,digits "20020200"),
    (1,digits "2021212"),
    (1,digits "1220"),
    (0,digits "20021220002020"),
    (1,digits "200202012221212"),
    (1,digits "2002020001220200202"),
    (1,digits "202121212120200212"),
    (1,digits "20021222120122020212"),
    (2,digits "212012121212"),
    (1,digits "200122020212012"),
    (1,digits "200202020212"),
    (1,digits "200202000202"),
    (1,digits "2021212201220"),
    (1,digits "122000202020"),
    (0,digits "2002122000202012221212"),
    (1,digits "2002122000202012220201220"),
    (1,digits "200212200020201222020012120202")])
  decide +kernel

private theorem pass1 : Works fence (Field.register true) ([true,false] ++ path true) 18 := by
  apply checked (q:=[
    (1,digits "2002020001220200202020202020202"),
    (1,digits "20212121212020021200212212002"),
    (1,digits "2002122212012202021212212122120"),
    (1,digits "2002020202122001220122012122"),
    (1,digits "20212201212121212221212002"),
    (1,digits "122222021201221201212120"),
    (0,digits "2002122000202012222202121222021"),
    (1,digits "2002122000202012220200122012221"),
    (1,digits "20020201222121222201220121200"),
    (1,digits "2002020001220200202020212212121"),
    (1,digits "2002020001220122121220202122120"),
    (1,digits "2002020001220122120020212121212"),
    (1,digits "2021212121212121212222021212"),
    (1,digits "2002122212012202021201220122"),
    (1,digits "2002020202122001220002122"),
    (1,digits "2021220121212121222212"),
    (1,digits "122222021201221201212"),
    (1,digits "12222202120122001220"),
    (1,digits "1222220212012201222012")])
  decide +kernel

theorem pass (d : Bool) : Works fence (Field.register true) ([true,false]++path d) 18 := by
  cases d
  · exact pass0
  exact pass1

theorem issue (d : Bool) : Works bridge (Field.register (!d)) (path d) 17 := by
  cases d
  · exact armed0
  exact armed1

theorem size (d : Bool) : Field.width (path d)=300 := by cases d <;> rfl

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade

end Rule30.Grid.Revisit.Visit
