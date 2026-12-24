import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinRide

/-!
The second reader has just one state after its own lock. It follows the selected ray independently.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Move onto the exact marked ray as soon as its offset is seen.
The offset is discarded. The guide never consults the other head. -/
def point : Int × Mode → Int × Option (Fin 27)
  | (z,.search a) => (z,some a)
  | (z,.carry i) => (z-↑i.val,none)

def steerAlone : Option (Fin 27) → Tape → Int × Option (Fin 27)
  | none,_ => (1,none)
  | some a,f => point (steer (.search a) f)

def pilot (x : Row) (t : Nat) := point (guide x t)

theorem alone (x : Row) (t : Nat) :
    let state := pilot x t
    let action := steerAlone state.2 (Sweep.window x t state.1)
    pilot x (t+1)=(state.1+action.1,action.2) := by
  unfold pilot
  rw [guide]
  cases guide x t with
  | mk z s =>
    cases s with
    | carry i =>
      dsimp only [point,steer,steerAlone]
      exact Prod.ext (by dsimp only;omega) rfl
    | search a =>
      dsimp only [point,steerAlone]
      cases steer (.search a) (Sweep.window x t z) with
      | mk d m =>
        cases m with
        | search v => rfl
        | carry i =>
          exact Prod.ext (by dsimp only [point];omega) rfl

theorem strideBound (m : Option (Fin 27)) (f : Tape) :
    -4≤(steerAlone m f).1 ∧ (steerAlone m f).1≤1 := by
  cases m with
  | none => simp [steerAlone]
  | some a =>
    simp only [steerAlone,steer]
    split
    · simp [point]
    split
    · simp [point]
    simp only [point,slot]
    omega

variable {x : Row} {w i t : Nat}

theorem hunting (h : Base x) (e : t≤sight w) :
    (pilot (change x (ray w+i)) t).1=shift t := by
  rw [pilot]
  by_cases l : t≤16
  · rw [atLaunch _ _ l];rfl
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 16≤t by omega)
  change (point (guide _ (sight v))).1=_
  rw [arriving h (by unfold ray sight at *;omega)]
  rfl

theorem locked (h : Base x) (l : i<5) (e : sight w<t) :
    (pilot (change x (ray w+i)) t).1=site t (ray w+i) := by
  rw [pilot,Mark.follow h l e]
  dsimp only [point,slot]
  rw [Nat.mod_eq_of_lt l]
  unfold site
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
