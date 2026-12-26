import Rule30.SuccinctBalanceThirdRun
import Rule30.SuccinctBalanceThirdBit

/-! One initial row launches all of the full additions. A separate
enable bit controls the initial physical report. No choice of the
record number enters the definition of the orbit. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Triple
open Rearm (Machine West)

attribute [local irreducible] Rule30.run
set_option maxHeartbeats 5200000
set_option maxRecDepth 4100

def stock0 : Quad.Plan := fun _ => (false,false)
def row (v : Plan) (b : Bool) : Row := fun i =>
  if i≤ -2 then Wall.supplyAt 0 (feed v 0) (-i-2).toNat else Quad.row stock0 [] b i

theorem boundary (v : Plan) (b : Bool) : West (row v b) 2=Wall.supplyAt 0 (feed v 0) := by
  funext i
  change row v b (-↑(2+i:Nat))=_
  rw [row,if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]

theorem east (v : Plan) (b : Bool) (i : Int) (l : 19≤i) :
    row v b i=Wall.eastern 0 i := by
  rw [row,if_neg (by omega)]
  exact Quad.east _ _ _ _ (by rw [Quad.length,List.length_nil];omega)

theorem blank (v : Plan) (t : Nat) : ¬Tile.fires (run (row v false) t) := by
  have h : ∀i≥(-1:Int),row v false i=Quad.row stock0 [] false i :=
    fun _ _ => if_neg (by omega)
  have b : Quiet (row v false) 2 23 := by
    intro i
    rw [←Quad.off stock0 [] i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same h _ _ (by omega),Ruler.same h _ _ (by omega)]
  rw [Tile.located]
  exact Safe.excludes (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide))
    (by decide) (boundary _ _) b _ _ (by omega)

theorem arrival (v : Plan) : Arrival (row v true) 2 23 (6+29*0) := by
  have a := Quad.arrival stock0 []
  rw [show count []=0 by decide,Nat.mul_zero] at a
  exact Meter.same a (fun _ _ => if_neg (by omega))

theorem launch (v : Plan) : Machine (frame (row v true) 6) 2 0 (feed v 0) :=
  Rearm.common (by decide) (arrival _) (boundary _ _)

theorem onset (v : Plan) : Tile.first (row v true) 1025 := by
  have f := launch v
  rw [unfoldFeed] at f
  constructor
  · rw [Tile.located]
    have z := alarm f
    rw [←Ruler.add] at z
    exact z
  intro i l
  rw [Tile.located]
  by_cases h : i<6
  · exact shield (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide)) (by decide)
      (boundary _ _) (arrival v).prior _ _ (by omega)
  have z := Balance.quiet f (r:=i-6) (by omega)
  rw [←Ruler.add,show 6+(i-6)=i by omega,show 2+(473+(i-6))=i+469 by omega] at z
  exact z

theorem located (v : Plan) (j : Nat) :
    wordAt (run (row v true) (17711+32915*j)) (-6448-11798*↑j) (sum (v j)) := by
  have z := added (ongoing (launch v) j)
  rw [←Ruler.add,←Ruler.add,Nat.zero_add,
    show 6+(32915*j+17705)=17711+32915*j by omega] at z
  simp only [wordAt,Ruler.frame] at z
  simp only [wordAt]
  rw [show (-↑(2+44713*j+24157:Nat):Int)-2+↑(17711+32915*j:Nat)=
    -6448-11798*↑j-2 by omega] at z
  rw [show (-↑(2+44713*j+24157:Nat):Int)-1+↑(17711+32915*j:Nat)=
    -6448-11798*↑j-1 by omega] at z
  rw [show (-↑(2+44713*j+24157:Nat):Int)+1+↑(17711+32915*j:Nat)=
    -6448-11798*↑j+1 by omega] at z
  rw [show (-↑(2+44713*j+24157:Nat):Int)+2+↑(17711+32915*j:Nat)=
    -6448-11798*↑j+2 by omega] at z
  rw [show (-↑(2+44713*j+24157:Nat):Int)+↑(17711+32915*j:Nat)=
    -6448-11798*↑j by omega] at z
  exact z

theorem sequence (v : Plan) (j : Nat) :
    let x := row v true
    let t := 17711+32915*j
    let o : Int := -6448-11798*↑j
    let m := sum (v j)
    (run x t o).toNat+2*(run x t (o+1)).toNat=m ∧
    run x (t+1) (o-1)=decide (m=0) ∧ run x (t+1) o=decide (m=1) ∧
    run x (t+1) (o+1)= !m.testBit 0 :=
  consume (located v j) (small _)

end Product.Balance.Triple

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
