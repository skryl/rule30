import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchNext
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchChoice

/-! One explicit physical initialization for the second
selector. Three more literal inputs occupy the adjacent
rays and the last high at minus 39 anchors the scanner.
Every rank from 13 onward lies strictly west of this board. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


structure Input where
  a : Bool
  g : Bool
  z : Bool
  u : Bool
  v : Bool
  w : Bool

def root (d : Input) : Spine.Frame :=
  let y := fun i : Int => if i= -36 then d.u else if i= -37 then d.v else
    if i= -38 then d.w else decide (i= -39)
  ⟨place y false false d.a true false ⟨d.g,d.z⟩,-39⟩

def loadedRow (d : Input) (bs : List Bool) := Spine.load (root d) 0 64 13 bs

theorem eastern (d : Input) :
    Suffix (root d).row 0 (-35) (bits false false d.a true false ⟨d.g,d.z⟩) :=
  Drive.load _ _ _

theorem valid (d : Input) : Spine.Valid (root d) 0 64 := by
  have h : Holds (root d).row false false d.a true false := trim (eastern d)
  refine ⟨(pins h).east,⟨rfl,?_⟩,h.beacon,h.clock⟩
  intro i l
  change i< -39 at l
  simp only [root,place,install,if_pos (show i< -35 by omega),
    if_neg (show i≠ -36 by omega),if_neg (show i≠ -37 by omega),
    if_neg (show i≠ -38 by omega),decide_eq_false (show i≠ -39 by omega)]

theorem outside {r : Spine.Frame} {p q a b e : Bool}
    (v : Spine.Valid r 0 64) (h : Holds r.row p q a b e) (k : Nat) :
    r.pos 0 64 (7+k)< -33-↑k := by
  apply Spine.Mark.west (v.field.mark (7+k))
  rw [pulse,Nat.pow_add,←Nat.mul_assoc]
  exact (cycle h).extend k

theorem fresh (d : Input) : Spine.Fresh (root d) 0 64 13 :=
  outside (valid d) (show Holds _ false false d.a true false from trim (eastern d)) 6

theorem installAll (d : Input) (bs : List Bool) :
    Spine.Image (root d) (loadedRow d bs) 0 64 13 bs :=
  Spine.compile (valid d) (fresh d) bs

theorem intact (d : Input) (bs : List Bool) :
    Shared (-39) (loadedRow d bs).row (root d).row := by
  have g : (root d).pos 0 64 13< -39 := fresh d
  exact fun i l => (installAll d bs).untouched _ (by omega)

theorem pinsDown (d : Input) (bs : List Bool) :
    let x := (loadedRow d bs).row
    x (-29)=d.a ∧ x (-34)=d.g ∧ x (-35)=d.z ∧ x (-36)=d.u ∧ x (-37)=d.v ∧
      x (-38)=d.w ∧ x (-39)=true := by
  dsimp only
  rw [intact d bs _ (by decide),intact d bs _ (by decide),intact d bs _ (by decide),
    intact d bs _ (by decide),intact d bs _ (by decide),intact d bs _ (by decide),
    intact d bs _ (by decide)]
  exact ⟨(pins (show Holds _ false false d.a true false from trim (eastern d))).high,
    (start _ _).symm.trans (((eastern d) 1).trans (apart ..).2.1),
    (start _ _).symm.trans (((eastern d) 0).trans (apart ..).1),rfl,rfl,rfl,rfl⟩

theorem unchanged (d : Input) (bs : List Bool) :
    Suffix (loadedRow d bs).row 0 (-35) (bits false false d.a true false ⟨d.g,d.z⟩) := by
  intro i
  rw [start,intact d bs _ (by omega),←start (root d).row,eastern]

theorem repeating (d : Input) (bs : List Bool) (m : Nat) :
    let r := loadedRow d bs
    Block r.row m false false d.a true false ∧ Routing r.row m d.a ∧
      Chain r.row 0 (-38) (8192*m+readAt d.a) := by
  have u := unchanged d bs
  have v := (installAll d bs).valid
  exact ⟨block u m,dynamic u m,proceeds v.high (by decide) v.left _⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
