import Rule30.TagRelayTransit
import Rule30.HiddenTileHollyFourMemory

/-! A common interface from sixteen distinct Holly Four shells to
sixteen distinct delays on the period-101 eastbound lane. Only the
first 30 packet sites depend on the label. The next 787 sites are
shared. Everything east of those 817 sites is unconstrained. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Four (Nibble shell span Store)
open Rotor.Front.Pair.Compass (Lane Aligned stock bit)
open Ruler (frame)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Transit (Sent Contact)

def delay (i : Nibble) : Nat := [7,15,19,17,5,8,14,10,1,3,18,16,6,0,13,11][i.val]!
def tick (i : Nibble) : Nat := [717,399,225,277,769,686,420,574,953,881,296,308,748,974,451,533][i.val]!
def gap (i : Nibble) : Int := [-831,-464,-267,-334,-898,-793,-493,-672,-1104,-1019,-341,-372,-869,-1133,-531,-625][i.val]!
def extra (i : Nibble) : Nat := [32,71,92,85,25,36,68,49,3,12,84,81,28,0,64,54][i.val]!
def patch : Nat := 0x3328ace3678b2e86
def guardBits : Nat := 0x106028913caf6e5e7cc87
def input (i : Nibble) := join 1 30 (shell i) guardBits
def west : Row := fun j => if j< -64 then stock 47 j else patch.testBit (j+64).toNat
def Trigger (x : Row) (i : Nibble) := Routing.Op.LeftEq x west ∧ Has x 0 817 (input i)
private def preamble : Nat := 0x3328ace3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6
private def packed (i : Nibble) := join 1 2012 preamble (input i)
private def width (i : Nibble) : Nat := (2012+gap i+2).toNat

set_option maxRecDepth 18000
set_option maxHeartbeats 180000000

def plan : Transit.Plan Nibble where
  phase := 47
  base := 974
  origin := -1133
  margin := 98
  offset := delay
  start := tick
  place := gap
  extra := extra
  geometry := by decide +kernel
  aligned := by unfold Aligned;decide +kernel
  center := by decide

theorem distinct (i j : Nibble) : delay i=delay j ↔ i=j := by decide +revert +kernel

theorem range (i : Nibble) : delay i≤19 := by decide +revert +kernel

private theorem fits (i : Nibble) :
    tick i≤974 ∧ -1133≤gap i ∧ gap i≤ -64 ∧ width i+2*tick i≤2012+817 :=
  by decide +revert +kernel

private theorem low : ∀i : Fin 2012,preamble.testBit i.val=west (-2012+i.val) :=
  by decide +kernel

private theorem high : ∀i : Nibble,span i≤30 ∧ Rule30.Packet.agree (span i) (input i) (shell i)=true :=
  by decide +kernel

private def tape : Nat := 0x6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547
private theorem tape_bit : ∀i : Fin 2113,tape.testBit i.val=bit i.val :=
  by decide +kernel
private def shift (i : Nibble) := ((95-2012+11*↑(47+tick i):Int)%101).toNat
private def target (i : Nibble) :=
  (tape >>> shift i) ^^^ 2^(2012+gap i).toNat

private theorem exactBits (i : Nibble) :
    Rule30.Packet.agree (width i) (evolve (packed i) (tick i)) (target i)=true :=
  by decide +revert +kernel

variable {x y : Row} {i : Nibble} {n : Nat}

theorem Trigger.packet (h : Trigger x i) : Store x west i :=
  ⟨h.1,h.2.replace (by have := high i;omega) (high i).2⟩

private theorem Trigger.has (h : Trigger x i) : Has x (-2012) (2012+817) (packed i) := by
  have a : Has x (-2012) 2012 preamble := by
    intro j l
    rw [h.1 _ (by omega)]
    exact low ⟨j,l⟩
  exact a.append h.2

private theorem Trigger.edge (h : Trigger x i) (j : Int) (l : j≤gap i+1) :
    frame x (tick i) j=(if j=gap i then false else stock (47+tick i) j) := by
  have b := fits i
  by_cases a : j< -2012
  · rw [if_neg (by omega),←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ e
    rw [h.1 _ (by omega),west,if_pos (by omega)]
  let r := (j+2012).toNat
  have er : (-2012:Int)+↑r=j := by unfold r;omega
  have p := (h.has.after (tick i) b.2.2.2).replace (Nat.le_refl _) (exactBits i)
  have u := p r (by unfold width;omega)
  rw [frame,show j+↑(tick i) = -2012+↑(tick i)+↑r by omega,←u,target,
      Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_two_pow]
  have v := tape_bit ⟨shift i+r,by unfold shift;omega⟩
  dsimp only at v
  rw [v,bit.same (j:=95+j+11*↑(47+tick i)) (by unfold shift;omega)]
  by_cases c : j=gap i
  · have d := plan.aligned i
    change (95+(gap i-3)+11*↑(47+tick i))%101=90 at d
    rw [if_pos c,bit.same (j:=93) (by omega)]
    have e : r=(2012+gap i).toNat := by omega
    rw [e]
    simp
    decide
  simp [c,stock,show r≠(2012+gap i).toNat by omega,show (2012+gap i).toNat≠r by omega]

theorem Trigger.entered (h : Trigger x i) : Transit.Entered plan x i := by
  have a := plan.aligned i
  change Aligned .right (47+tick i) (gap i-3) at a
  refine ⟨?_,a,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro j l
    rw [h.1 _ (by omega),west,if_pos l]
    rfl
  · intro r l
    change r<5 at l
    change frame x (tick i) (gap i-3+r)=_
    rw [h.edge _ (by omega),stock,bit.same (j:=90+r)
      (by unfold Aligned at a;change _=90 at a;omega)]
    simp only [show gap i-3+r=gap i ↔ r=3 by omega]
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro j l
  change j<gap i-3 at l
  change frame x (tick i) j=_
  rw [h.edge _ (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]
  rfl

end Rule30.TagRelay.Sixteen
