import Rule30.HiddenTileTwigCritical
import Rule30.CompassTravel

/-! Four live packet states launch the same eastbound marker
at four consecutive phase offsets on the same period-101 plate. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Rotor.Front.Pair.Compass (Lane Aligned stock bit)
open Ruler (frame)
open Routing.Op (LeftEq)

def order (i : Slot) : Slot := [2,3,1,0][i.val]!
def tick (i : Slot) : Nat := [179,68,67,56][i.val]!
def gap (i : Slot) : Int := [-190,-80,-69,-49][i.val]!
def extra (i : Slot) : Nat := [0,12,13,15][i.val]!
def low : Row := fun j => if j< -12 then stock 86 j else (0xe1c:Nat).testBit (j+12).toNat
def pulse (i : Slot) : Nat := [
  0xfec758baabef8c6718127ebbc6ace3faab4edffb24453,
  0x4a44b003abe51ab65f698ae2bec2bd163f5bf91324453,
  0x5d0139d16e35335e7b022c94891f088a9b2e73b3f0e16,
  0x9393615145ecf85b8bbd05b54b888553d319929bf0e16][i.val]!
def preamble :=
  0xe1cb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f
def packed (i : Slot) := Plan.Packed.join 1 400 preamble (pulse i)
def Trigger (x : Row) (i : Slot) := LeftEq x low ∧ Strip x 0 180 (pulse i)

set_option maxHeartbeats 20000000
set_option maxRecDepth 5000

theorem warm : ∀i : Slot,180≤(Twig.train (order i) 80).1 ∧
    (Twig.train (order i) 80).2%2^180=pulse i := by decide +kernel

theorem times : ∀i : Slot,
    tick i+10*extra i=179+9*i.val ∧ gap i-9*extra i= -190+2*i.val ∧
    tick i≤179 ∧ -190≤gap i ∧ gap i≤ -49 ∧ gap i+2*↑(tick i)≤170 ∧
    Aligned .right (86+tick i) (gap i-3) := by
  unfold Aligned
  decide +kernel

private theorem input : ∀i : Fin 400, preamble.testBit i=low (-400+i.val) := by decide +kernel

private theorem picture : ∀i : Slot,∀r : Fin 400,
    -400+(↑r.val:Int)≤gap i+1 →
    (Packet.evolve (packed i) (tick i)).testBit r.val=
      (if -400+(↑r.val:Int)=gap i then false else stock (86+tick i) (-400+r.val)) := by
  decide +kernel

variable {x : Row} {i : Slot}

theorem Trigger.raw (h : Trigger x i) : Packet.Has x (-400) 580 (packed i) := by
  have a : Packet.Has x (-400) 400 preamble := by
    intro k l
    rw [h.1 _ (by omega)]
    exact input ⟨k,l⟩
  apply a.append (m:=180)
  rw [show (-400:Int)+↑(400:Nat)=0 by decide]
  exact fun k l => (h.2 k l).symm

theorem Trigger.edge (h : Trigger x i) (j : Int) (l : j≤gap i+1) :
    frame x (tick i) j=(if j=gap i then false else stock (86+tick i) j) := by
  have u := times i
  by_cases a : j< -400
  · rw [if_neg (by omega),←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ b
    rw [h.1 _ (by omega),low,if_pos (by omega)]
  let k := (j+400).toNat
  have e : (-400:Int)+↑k=j := by unfold k;omega
  have p := h.raw.after (m:=k+1) (tick i) (by omega) k (by omega)
  have z := picture i ⟨k,by omega⟩ (by dsimp;omega)
  dsimp only at z
  rw [frame,←show (-400:Int)+↑(tick i)+↑k=j+↑(tick i) by omega,←p,z,e]

theorem Trigger.begins (h : Trigger x i) :
    Lane .right (frame x (tick i)) (86+tick i) (gap i-3) := by
  have a := (times i).2.2.2.2.2.2
  refine ⟨a,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro r l
    change r<5 at l
    rw [h.edge _ (by omega),stock,bit.same (j:=90+r) (by unfold Aligned at a;change _=90 at a;omega)]
    simp only [show gap i-3+r=gap i ↔ r=3 by omega]
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro j l
  rw [h.edge _ (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]

end Rule30.HiddenTile.Ivy
