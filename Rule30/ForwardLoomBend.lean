import Rule30.HiddenTileAdderCode
import Rule30.HiddenTileThree

/-! A compatible seven-cell join from the 26-site carrier
to an 85-site medium. The heading is a fixed physical site.
Both sides evolve under the same rule on every tick. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile Ruler

def wall := 0xc80a1febc9196dc314f83
def join : Nat → Nat
  | 1 => 0x154cc
  | 2 => 0x6b4b
  | 3 => 0x5575
  | 4 => 0x1aa55
  | 5 => 0xaa59
  | 6 => 0x13396
  | _ => 0xd295

def west (t : Nat) (i : Int) :=
  wall.testBit ((i+7+15*↑(t%17))%85).toNat

def ground (t : Nat) (i : Int) :=
  if i< -7 then west t i
  else if i<0 then (join (-i).toNat).testBit (t%17)
  else lane false t i

private theorem unit : ∀ u : Fin 85,
    wall.testBit ((u.val+15)%85)=localRule (wall.testBit u.val)
      (wall.testBit ((u.val+1)%85)) (wall.testBit ((u.val+2)%85)) :=
  by decide +kernel

private theorem small : ∀ t : Fin 17, ∀ i : Fin 9,
    ground (t.val+1) (↑i.val-9)=localRule (ground t.val (↑i.val-9))
      (ground t.val (↑i.val-9+1)) (ground t.val (↑i.val-9+2)) := by decide +kernel

theorem forward (t : Nat) (i : Int) (hi : i<0) :
    ground (t+1) i=localRule (ground t i) (ground t (i+1)) (ground t (i+2)) := by
  by_cases h : i< -9
  · simp only [ground,if_pos (show i< -7 by omega),if_pos (show i+1< -7 by omega),
      if_pos (show i+2< -7 by omega),west]
    let m := ((i+7+15*↑(t%17))%85).toNat
    have e := unit ⟨m,by unfold m;omega⟩
    dsimp only at e
    rw [show ((i+7+15*↑((t+1)%17))%85).toNat=(m+15)%85 by unfold m;omega,
      show ((i+1+7+15*↑(t%17))%85).toNat=(m+1)%85 by unfold m;omega,
      show ((i+2+7+15*↑(t%17))%85).toNat=(m+2)%85 by unfold m;omega]
    exact e
  have a := small ⟨t%17,by omega⟩ ⟨(i+9).toNat,by omega⟩
  dsimp only at a
  rw [show (↑(i+9).toNat:Int)-9=i by omega] at a
  simp only [ground,west,lane,clock, Nat.mod_mod,show (t%17+1)%17=(t+1)%17 by omega] at a ⊢
  exact a

def date (n : Nat) := Phase.transit n+9
def sender (n : Nat) := Phase.start n-1
def inlet (n : Nat) := Phase.lip (sender n) n
theorem here (n : Nat) : inlet n + ↑(date n) = 0 := by
  unfold inlet sender date Phase.start Phase.lip Phase.transit
  omega

def seed (n : Nat) (a : Bool) : Row := fun i =>
  if i<inlet n then ground 0 (i-inlet n) else Phase.source (sender n) a i

variable (n : Nat) (a : Bool)

theorem east (t : Nat) (i : Int) (hi : i≥inlet n) :
    frame (seed n a) t i=frame (Phase.source (sender n) a) t i := by
  apply Ruler.same (a:=inlet n) _ _ _ hi
  intro j hj
  rw [seed,if_neg (by omega)]

theorem preserved {t : Nat} (ht : t≤date n) :
    ∀ i<inlet n,frame (seed n a) t i=ground t (i-inlet n) := by
  induction t with
  | zero =>
    intro i hi
    rw [origin,seed,if_pos hi]
  | succ t ih =>
    have u (i : Int) (h : i<inlet n+2) : frame (seed n a) t i=ground t (i-inlet n) := by
      by_cases l : i<inlet n
      · exact ih (by omega) i l
      rw [east _ _ _ _ (by omega),ground,if_neg (by omega),if_neg (by omega)]
      exact Phase.pair (Phase.loaded _ _) n (by change t<date n;omega) i (by change inlet n≤i;omega) h
    intro i hi
    rw [HiddenTile.advance,u i (by omega),u (i+1) (by omega),u (i+2) (by omega),
      show i+1-inlet n=i-inlet n+1 by omega, show i+2-inlet n=i-inlet n+2 by omega,
      forward _ _ (by omega)]

end Rule30.ForwardLoom.Bend
