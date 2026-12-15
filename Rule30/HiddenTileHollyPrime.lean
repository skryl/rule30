import Rule30.HiddenTileHollyClimb

/-! The common 29-cell patch turns the eight input values
into eight consecutive offsets of one eastbound signal. -/
namespace Rule30.HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass (Lane Aligned stock bit)
open Ruler (frame)
open Routing.Op (LeftEq)

def tick (i : Value) : Nat := [351,350,309,258,227,146,115,114][i.val]!
def gap (i : Value) : Int := [-407,-396,-349,-293,-255,-172,-134,-123][i.val]!
def extra (i : Value) : Nat := [0,1,6,12,16,25,29,30][i.val]!
def low : Row := fun j => if j< -29 then stock 99 j else (0xe6f6243:Nat).testBit (j+29).toNat
def preamble := 0x737b1219bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974
def packed (i : Value) := Plan.Packed.join 1 732 preamble (pulse i)
def Trigger (x : Row) (i : Value) := LeftEq x low ∧ Strip x 0 308 (pulse i)

set_option maxHeartbeats 80000000
set_option maxRecDepth 8000

theorem times : ∀i : Value,
    tick i+10*extra i=351+9*i.val ∧ gap i-9*extra i= -407+2*i.val ∧
    tick i≤351 ∧ -407≤gap i ∧ gap i≤ -123 ∧ gap i+2*↑(tick i)≤306 ∧
    Aligned .right (99+tick i) (gap i-3) := by
  unfold Aligned
  decide +kernel

private theorem input : ∀i : Fin 732, preamble.testBit i=low (-732+i.val) := by decide +kernel

private theorem picture : ∀i : Value,∀r : Fin 732,
    -732+(↑r.val:Int)≤gap i+1 →
    (Packet.evolve (packed i) (tick i)).testBit r.val=
      (if -732+(↑r.val:Int)=gap i then false else stock (99+tick i) (-732+r.val)) := by
  decide +kernel

variable {x : Row} {i : Value}

theorem Trigger.raw (h : Trigger x i) : Packet.Has x (-732) 1040 (packed i) := by
  have a : Packet.Has x (-732) 732 preamble := by
    intro k l
    rw [h.1 _ (by omega)]
    exact input ⟨k,l⟩
  apply a.append (m:=308)
  rw [show (-732:Int)+↑(732:Nat)=0 by decide]
  exact fun k l => (h.2 k l).symm

theorem Trigger.edge (h : Trigger x i) (j : Int) (l : j≤gap i+1) :
    frame x (tick i) j=(if j=gap i then false else stock (99+tick i) j) := by
  have u := times i
  by_cases a : j< -732
  · rw [if_neg (by omega),←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ b
    rw [h.1 _ (by omega),low,if_pos (by omega)]
  let k := (j+732).toNat
  have e : (-732:Int)+↑k=j := by unfold k;omega
  have p := h.raw.after (m:=k+1) (tick i) (by omega) k (by omega)
  have z := picture i ⟨k,by omega⟩ (by dsimp;omega)
  dsimp only at z
  rw [frame,←show (-732:Int)+↑(tick i)+↑k=j+↑(tick i) by omega,←p,z,e]

theorem Trigger.begins (h : Trigger x i) :
    Lane .right (frame x (tick i)) (99+tick i) (gap i-3) := by
  have a := (times i).2.2.2.2.2.2
  refine ⟨a,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro r l
    change r<5 at l
    rw [h.edge _ (by omega),stock,bit.same (j:=90+r) (by unfold Aligned at a;change _=90 at a;omega)]
    simp only [show gap i-3+r=gap i ↔ r=3 by omega]
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro j l
  rw [h.edge _ (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]

end Rule30.HiddenTile.Holly.Home
