import Rule30.HiddenTileHollyNineClimb

/-! A common 24-site patch produces nine distinct delays in the
period-101 eastbound lane. All eastern continuations remain free. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass (Lane Aligned stock bit)
open Ruler (frame)
open Routing.Op (LeftEq)
open Stride (elapsed checkSteps parse sound)

def tick (i : Phase) : Nat := [511,347,132,510,394,91,263,438,385][i.val]!
def gap (i : Phase) : Int := [-592,-404,-160,-581,-416,-113,-288,-496,-418][i.val]!
def extra (i : Phase) : Nat := [0,20,46,1,18,51,32,10,18][i.val]!
def low : Row := fun j => if j< -24 then stock 66 j else (0xbbab41:Nat).testBit (j+24).toNat
def preamble := 0xbbab41a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71
def packed (i : Phase) := Plan.Packed.join 1 1048 preamble (pulse i)
def Trigger (x : Row) (i : Phase) := LeftEq x low ∧ Strip x 0 400 (pulse i)
private def edgePath (i : Phase) := parse [
  "3333333333333333333333333333333333333333333333333333333333333333331333333333333333333333333333333333133333333313331333333333333333333333333333333333333333133333333333333313133",
  "333333333333333333333333333333333333333333333333333333333333333333333333333133333333333333333333333333333333333333331",
  "33333333333333333333333333333333333333333333",
  "333333333333333333333333333333333333333333333333333333333333333333333333133131333333333333333333313313113333333333333313333313331333333333333333333133331333333333133333333333133331",
  "3333333333333333333333333333333333333333333333333333333333333333333333333333333133313333333113333333333333333333333313333333333133333331",
  "3333333333333333333333333333331",
  "33333333333333333333333333333333333333333333333333333333333333333333133333333333333333331",
  "333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331313333333333333333333311333333333333333313333331",
  "3333333333333333333333333333333333333333333333333333333333333333333333333333333113333333331133313333333333333333333333333333333333311"][i.val]!
def goal (i : Phase) := ((1048:Int)+gap i+2).toNat
def picture (i : Phase) := (Rule30.Packet.evolve (packed i) (tick i))

set_option maxHeartbeats 150000000
set_option maxRecDepth 12000

theorem times : ∀i : Phase,
    tick i+10*extra i=511+9*delay i ∧ gap i-9*extra i= -592+2*delay i ∧
    tick i≤511 ∧ -592≤gap i ∧ gap i≤ -113 ∧
    Aligned .right (66+tick i) (gap i-3) := by
  unfold Aligned
  decide +kernel

private theorem input : ∀i : Fin 1048,preamble.testBit i=low (-1048+i.val) := by decide +kernel

private theorem check (i : Phase) :
    elapsed (edgePath i)=tick i ∧
      checkSteps (picture i) (goal i) 1448 (packed i) (edgePath i)=true := by
  decide +revert +kernel

private theorem shown : ∀i : Phase,∀r : Fin 1048,
    -1048+(↑r.val:Int)≤gap i+1 →
    (picture i).testBit r.val=
      (if -1048+(↑r.val:Int)=gap i then false else stock (66+tick i) (-1048+r.val)) := by
  decide +kernel

variable {x : Row} {i : Phase}

theorem Trigger.raw (h : Trigger x i) : Packet.Has x (-1048) 1448 (packed i) := by
  have a : Packet.Has x (-1048) 1048 preamble := by
    intro k l
    rw [h.1 _ (by omega)]
    exact input ⟨k,l⟩
  apply a.append (m:=400)
  rw [show (-1048:Int)+↑(1048:Nat)=0 by decide]
  exact fun k l => (h.2 k l).symm

theorem Trigger.edge (h : Trigger x i) (j : Int) (l : j≤gap i+1) :
    frame x (tick i) j=(if j=gap i then false else stock (66+tick i) j) := by
  have u := times i
  by_cases a : j< -1048
  · rw [if_neg (by omega),←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ z
    rw [h.1 _ (by omega),low,if_pos (by omega)]
  let k := (j+1048).toNat
  have e : (-1048:Int)+↑k=j := by unfold k;omega
  have p := sound h.raw (check i).2
  rw [(check i).1] at p
  have w := p k (by unfold goal;omega)
  have z := shown i ⟨k,by omega⟩ (by dsimp;omega)
  dsimp only at z
  rw [frame,←show (-1048:Int)+↑(tick i)+↑k=j+↑(tick i) by omega,←w,z,e]

theorem Trigger.begins (h : Trigger x i) :
    Lane .right (frame x (tick i)) (66+tick i) (gap i-3) := by
  have a := (times i).2.2.2.2.2
  refine ⟨a,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro r l
    change r<5 at l
    rw [h.edge _ (by omega),stock,bit.same (j:=90+r) (by unfold Aligned at a;change _=90 at a;omega)]
    simp only [show gap i-3+r=gap i ↔ r=3 by omega]
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro j l
  rw [h.edge _ (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]

end Rule30.HiddenTile.Holly.Home.Nine
