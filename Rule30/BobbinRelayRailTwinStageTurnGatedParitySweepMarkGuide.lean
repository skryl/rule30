import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkCheck

/-!
The guide has 27 acquisition states and five locked states. It starts at the original cursor on tick zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

inductive Mode where
  | search (age : Fin 27)
  | carry (offset : Fin 5)

def age (t : Nat) : Fin 27 := ⟨min t 26,by omega⟩
def slot (i : Nat) : Fin 5 := ⟨i%5,by omega⟩

/-- The guide neither reads the other head nor has a time or position
input. It steps four sites west during search and one site east on lock. -/
def steer (m : Mode) (f : Tape) : Int × Mode :=
  match m with
  | .carry i => (1,.carry i)
  | .search a =>
    let keep : Int × Mode := (-4,.search (age (a.val+1)))
    if a.val<16 then keep
    else match choose (code (a.val-16)).testBit f with
      | none => keep
      | some i => (1,.carry (slot i))

def guide (x : Row) : Nat → Int × Mode
  | 0 => (-951,.search (age 0))
  | t+1 =>
    let old := guide x t
    let next := steer old.2 (Sweep.window x t old.1)
    (old.1+next.1,next.2)

theorem atLaunch (x : Row) (t : Nat) (h : t≤16) :
    guide x t=(shift t,.search (age t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : (age t).val=t := Nat.min_eq_left (by omega)
    rw [guide,ih (by omega)]
    dsimp only [steer]
    rw [e,if_pos (by omega)]
    exact Prod.ext (by dsimp only;unfold shift;omega) rfl

theorem ageStep (t : Nat) : age ((age t).val+1)=age (t+1) := by
  apply Fin.ext
  unfold age
  dsimp only
  omega

theorem search (w : Nat) (f : Tape) :
    steer (.search (age (sight w))) f=
      match choose (code (min w 10)).testBit f with
      | none => (-4,.search (age (sight w+1)))
      | some i => (1,.carry (slot i)) := by
  have a : 16≤(age (sight w)).val := by unfold age sight;dsimp only;omega
  have b : (age (sight w)).val-16=min w 10 := by unfold age sight;dsimp only;omega
  rw [steer]
  rw [if_neg (by omega),ageStep,b]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
