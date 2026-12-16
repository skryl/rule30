import Rule30.HiddenTileHollySixteenRun

/-! A common 24-site patch produces thirteen distinct delays in the
period-101 eastbound lane. All eastern continuations remain free. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Rotor.Front.Pair.Compass (Lane Aligned stock bit)
open Ruler (frame)
open Routing.Op (LeftEq)
open Stride (elapsed checkSteps parse sound)

def delay (i : Nibble) : Nat := [10,14,11,4,9,15,2,12,11,12,13,8,13,7,6,0][i.val]!
abbrev Symbol := Fin 13
def entry (s : Symbol) : Nibble := [15,6,3,14,13,11,4,0,2,7,10,1,5][s.val]!
def index (i : Nibble) : Symbol := [7,11,8,2,6,12,1,9,8,9,10,5,10,4,3,0][i.val]!

theorem retained (s : Symbol) : index (entry s)=s := by decide +revert +kernel
theorem distinct (i k : Nibble) : delay i=delay k ↔ index i=index k := by decide +revert +kernel
theorem short (i : Nibble) : delay i≤15 := by decide +revert +kernel

def tick (i : Nibble) : Nat := [405,91,364,581,416,60,763,223,284,273,142,397,162,428,489,715][i.val]!
def gap (i : Nibble) : Int := [-434,-111,-387,-653,-454,-73,-837,-250,-315,-295,-167,-447,-185,-485,-550,-814][i.val]!
def extra (i : Nibble) : Nat := [49,84,54,26,47,88,6,69,62,64,78,48,76,44,37,9][i.val]!
def low : Row := fun j => if j< -24 then stock 75 j else (0x70a566:Nat).testBit (j+24).toNat
def preamble := 0x70a566a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3
def batchPulse (i : Nibble) := Plan.Packed.join 1 1552 preamble (pulse i)
def Trigger (x : Row) (i : Nibble) := LeftEq x low ∧ Strip x 0 400 (pulse i)
private def edgePath (i : Nibble) := parse [
  "333333333333333333333333333333333333333333333333333333333333333333333333333313133331333333333333333333333333333313333131133333333331133333333",
  "3333333333333333333333333333331",
  "333333333333333333333333333333333333333333333333333333333333333333333133133333333311333333333133333333333313333133333333333333",
  "333333333333333333333333333333333333333333333333333333333333333333333333133333333331333333333333313331333333331333133333333333333333333333333333333333333333333333333113333333333331313333333313333333333",
  "33333333333333333333333333333333333333333333333333333333333333333333333333333331133331333333333131333333333113333333113333333333333333333133333331",
  "33333333333333333333",
  "33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331333333331333333333333333133333333333311333333333333333333133313313333333333333133331333333333333333333333333333333333333333333333333333333333333333333331333113",
  "133333333333333333333333333333333333333333333333333333333333333333333333333",
  "333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331331",
  "33333333333333333333333333333333333333333333333333333333333333333311333331311333333333331333333",
  "333333333333333333333333333333333333333333333331",
  "33333333333333333333333333333333333333333333333333333333333333333333333311333333331313333333333333333333313333333133333333333333333333133",
  "13333333333333333333333333333333333333333333333333333311",
  "33333333333333333333333333333333333333333333333333333333333333333333333333333333331333333333333331333331333333333333333333333333313333333333333313",
  "3333333333333333333333333333333333333333333333333333333333333333333333333331333333333313333333331333133333333333333313333333333313333333333331333333313333333333333333331",
  "33333333333333333333333333333333333333333333333333333333333333333331333333333333333333333333333333333333333333333333333333333333333333333333333333333333333133333333333331333333333333333333133333333133133333333331333333133333333333333313313333333"][i.val]!
def goal (i : Nibble) := ((1552:Int)+gap i+2).toNat
def picture (i : Nibble) := (Rule30.Packet.evolve (batchPulse i) (tick i))

set_option maxHeartbeats 300000000
set_option maxRecDepth 12000

theorem times : ∀i : Nibble,
    tick i+10*extra i=805+9*delay i ∧ gap i-9*extra i= -895+2*delay i ∧
    tick i≤763 ∧ -895≤gap i ∧ gap i≤ -73 ∧
    Aligned .right (75+tick i) (gap i-3) := by
  unfold Aligned
  decide +kernel

private theorem parts (P : Nat → Prop)
    (h : ∀b : Fin 2,∀i : Fin 776,P (776*b.val+i.val)) :
    ∀i : Fin 1552,P i.val := by
  intro i
  have e := h ⟨i.val/776,by omega⟩ ⟨i.val%776,by omega⟩
  simpa only [Nat.div_add_mod] using e

private theorem input : ∀i : Fin 1552,preamble.testBit i=low (-1552+i.val) := by
  apply parts (fun j => preamble.testBit j=low (-1552+j))
  decide +kernel

private theorem check (i : Nibble) :
    elapsed (edgePath i)=tick i ∧
      checkSteps (picture i) (goal i) 1952 (batchPulse i) (edgePath i)=true := by
  decide +revert +kernel

private theorem shown : ∀i : Nibble,∀r : Fin 1552,
    -1552+(↑r.val:Int)≤gap i+1 →
    (picture i).testBit r.val=
      (if -1552+(↑r.val:Int)=gap i then false else stock (75+tick i) (-1552+r.val)) := by
  intro i
  apply parts (fun j => -1552+(↑j:Int)≤gap i+1 →
    (picture i).testBit j=
      (if -1552+(↑j:Int)=gap i then false else stock (75+tick i) (-1552+j)))
  decide +revert +kernel

variable {x : Row} {i : Nibble}

theorem Trigger.raw (h : Trigger x i) : Packet.Has x (-1552) 1952 (batchPulse i) := by
  have a : Packet.Has x (-1552) 1552 preamble := by
    intro k l
    rw [h.1 _ (by omega)]
    exact input ⟨k,l⟩
  apply a.append (m:=400)
  rw [show (-1552:Int)+↑(1552:Nat)=0 by decide]
  exact fun k l => (h.2 k l).symm

theorem Trigger.edge (h : Trigger x i) (j : Int) (l : j≤gap i+1) :
    frame x (tick i) j=(if j=gap i then false else stock (75+tick i) j) := by
  have u := times i
  by_cases a : j< -1552
  · rw [if_neg (by omega),←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ z
    rw [h.1 _ (by omega),low,if_pos (by omega)]
  let k := (j+1552).toNat
  have e : (-1552:Int)+↑k=j := by unfold k;omega
  have p := sound h.raw (check i).2
  rw [(check i).1] at p
  have w := p k (by unfold goal;omega)
  have z := shown i ⟨k,by omega⟩ (by dsimp;omega)
  dsimp only at z
  rw [frame,←show (-1552:Int)+↑(tick i)+↑k=j+↑(tick i) by omega,←w,z,e]

theorem Trigger.begins (h : Trigger x i) :
    Lane .right (frame x (tick i)) (75+tick i) (gap i-3) := by
  have a := (times i).2.2.2.2.2
  refine ⟨a,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro r l
    change r<5 at l
    rw [h.edge _ (by omega),stock,bit.same (j:=90+r) (by unfold Aligned at a;change _=90 at a;omega)]
    simp only [show gap i-3+r=gap i ↔ r=3 by omega]
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro j l
  rw [h.edge _ (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]

end Rule30.HiddenTile.Holly.Home.Sixteen
