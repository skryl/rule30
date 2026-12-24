import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedLoop

/-! A charged slot can be replaced by a monotone front with two possible speeds. Only its changeover dates depend on the punch. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Flow.Paths Tag.Return.Needle
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G : Nat}

def duration (G : Nat) : Int := 30855*↑G
def widthRay (G : Nat) : Int := 45279*↑G
def middleRay (G : Nat) : Int := 23483*↑G
def slots (M : Machine) : Int := ↑(2*M.d : Nat)
def digit (M : Machine) (q : Int) := record M (q%slots M).toNat
def turn (M : Machine) (G : Nat) (q : Int) : Int :=
  15990*↑G + 15*(↑(digit M q)+1)
def rise (M : Machine) (G : Nat) (q r : Int) :=
  let a := middleRay G-turn M G q
  let b := widthRay G-duration G-a
  r + min r a + min (max 0 (r-turn M G q)) b

theorem count (M : Machine) : 0<slots M := by
  have := M.pos
  unfold slots
  omega

theorem slotNat (M : Machine) (k : Nat) :
    digit M k=record M (k%(2*M.d)) := by
  rfl

theorem cycle (M : Machine) (q r : Int) :
    digit M (q + slots M*r)=digit M q := by
  rw [digit,digit,Int.add_mul_emod_self_left]

theorem range (h : Fits M G) (q : Int) : digit M q<G := by
  have := Int.emod_lt_of_pos q (count M)
  have := M.pos
  apply room h
  unfold slots at *
  omega

theorem ticks (h : Fits M G) : 0<duration G := by
  have := positive h
  unfold duration
  omega

theorem bounds (h : Fits M G) (q : Int) :
    let a := middleRay G-turn M G q
    let b := widthRay G-duration G-a
    0≤a ∧ a≤turn M G q ∧ 0≤b ∧ turn M G q+b≤duration G ∧
    0≤turn M G q ∧ turn M G q<duration G := by
  have := range h q
  dsimp only [middleRay,turn,widthRay,duration]
  omega

theorem corners (h : Fits M G) (q : Int) :
    rise M G q 0=0 ∧ rise M G q (turn M G q)=middleRay G ∧
    rise M G q (duration G)=widthRay G := by
  have := bounds h q
  dsimp only [rise] at *
  omega

theorem slope (h : Fits M G) (q : Int) {u v : Int} (a : u≤v) :
    v-u ≤ rise M G q v-rise M G q u ∧ rise M G q v-rise M G q u ≤ 2*(v-u) := by
  have := bounds h q
  dsimp only [rise] at *
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
