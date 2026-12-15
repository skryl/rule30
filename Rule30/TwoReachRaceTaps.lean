import Rule30.TwoReachRaceSupport

/-!
All 32 subsets of the five possible controller states have raw
one-cell tests inside the first low slot of every stage closing.
The same row supports all these reads, under arbitrary continuation.
-/
namespace Rule30.Two.Reach.Race.Taps
open Feedback.Five (packet State eval compose Held slot Live load)
open Packet Stride Rule30.Plan.Packed
open Recurrent (frame translate)

abbrev Test := Fin 32

def date (g : Test) : Nat :=
  [0,29,16,0,3,2,7,0,3,1,11,8,14,6,5,4,8,4,0,10,9,21,2,12,1,1,0,4,0,3,12,0][g.val]!

def index (g : Test) : Nat :=
  [57,19,38,59,57,58,53,60,60,62,48,51,39,54,56,58,48,56,64,47,51,32,60,46,58,60,62,57,61,59,45,58][g.val]!

def site (g : Test) : Int := -57+date g+index g

def test (g : Test) (s : State) := g.val.testBit s.val

private def certificate (g : Test) (s : State) := Stride.parse ([
  "","","","","",
  "33313133333","11333333333","1133313331133","13133333333","31333333133",
  "333133","133333","133333","133333","313333",
  "","","","","",
  "3","3","3","3","3",
  "11","11","11","11","11",
  "133","133","133","133","313",
  "","","","","",
  "3","3","3","3","3",
  "1","1","1","1","1",
  "33311","11333","11333","13133","31313",
  "1133","1133","1133","1313","3131",
  "333131","113333","113333","131333","313133",
  "33","33","33","33","33",
  "113","113","113","131","311",
  "13","13","13","13","31",
  "1133","1133","1133","1313","3131",
  "13","13","13","13","31",
  "","","","","",
  "3331","1333","1333","1333","3133",
  "333","333","333","333","333",
  "3333333","113333133","113331333","3333333","3333333",
  "11","11","11","11","11",
  "3333","3333","113331","3333","3333",
  "1","1","1","1","1",
  "1","1","1","1","1",
  "","","","","",
  "13","13","13","13","31",
  "","","","","",
  "3","3","3","3","3",
  "3333","3333","113331","3333","3333",
  "","","","",""][5*g.val+s.val]!)

private def input (s : State) := join 1 57 (Monitor.Front.block false) (packet s)

theorem bounds (g : Test) :
    date g≤29 ∧ 0≤site g+↑(6*date g/13) ∧ site g+↑(6*date g/13)≤7 := by
  decide +revert +kernel

set_option maxHeartbeats 12000000 in
private theorem valid (g : Test) (s : State) :
    elapsed (certificate g s)=date g ∧
    checkSteps (evolve (input s) (date g)) (index g+1)
      65 (input s) (certificate g s)=true ∧
    (evolve (input s) (date g)).testBit (index g)=test g s := by
  decide +revert +kernel

theorem single {x y : Row} {s : State} (h : Held x (slot false y) s) (g : Test) :
    run x (date g) (site g)=test g s := by
  have a := Stride.sound ((Monitor.Front.packed h).append h.data) (valid g s).2.1
  rw [(valid g s).1] at a
  exact (a (index g) (by omega)).symm.trans (valid g s).2.2

open First
variable {d e : Shape} (x : Job d) (y : Job e) (p : Race.Plan)

theorem closing (h : Nat) :
    ∃ w, List.length w=count d e p h-5 ∧
      Feedback.Five.Serial.words (feed x y p) (count d e p h)=w++List.replicate 5 false := by
  rw [aligned]
  have q : ∃ u, code d e p h=u++[.low,.low,.low,.high,.high] := by
    cases h with
    | zero =>
      exact ⟨(p.flatMap (wires d e 0)),by simp [code,Flow.series,stages,Flow.mark]⟩
    | succ h =>
      exact ⟨code d e p h++p.flatMap (wires d e (h+1)),
        by simp [code,Flow.series,stages,Flow.mark]⟩
  obtain ⟨u,g⟩ := q
  refine ⟨u.map (value x y),?_,?_⟩
  · rw [List.length_map,show count d e p h=(code d e p h).length by rfl,g,List.length_append]
    simp
  rw [g,List.map_append]
  rfl

def start (d e : Shape) (p : Race.Plan) (h : Nat) := count d e p h-5

theorem observe (s : State) (h : Nat) (g : Test) :
    let n := start d e p h
    run (row x y p s) (39*n+date g) (site g-18*(n:Int))=test g (trace x y p s h) := by
  intro n
  obtain ⟨w,l,z⟩ := closing x y p h
  let f := feed x y p
  let k := count d e p h
  have a : Live (Dense.row f s) (Feedback.Five.Serial.words f k) (Dense.tape (Dense.drop f k)) s :=
    ⟨fun i hi => ((Dense.start f s).base i hi).trans (Dense.load_eq f k i hi),(Dense.start f s).data⟩
  have b := compiled x y p s h
  rw [← aligned,z,compose,Resident.rotate _ 5 rfl] at b
  rw [show Feedback.Five.Serial.words f k=w++List.replicate 5 false from z] at a
  have u := Feedback.Five.Live.execute a
  rw [b] at u
  have t := single (s:=trace x y p s h)
    (y:=load (List.replicate 4 false) (Dense.tape (Dense.drop f k))) u g
  unfold frame at t
  rw [translate,← run_add,show 13*(3*w.length)=39*n by unfold n start;omega,
    show 6*↑(3*w.length:Nat)=18*(n:Int) by unfold n start;omega] at t
  exact t

end Rule30.Two.Reach.Race.Taps
