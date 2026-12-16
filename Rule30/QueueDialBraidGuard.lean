import Rule30.QueueDialBraidBoard

/-! A three-site guard. The first two input sites toggle every tick.
When unequal, the adjacent western site toggles too, preserving
the identity of the successful branch at every ordinary tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Ruler (frame)
open Fast (Clock)
open Compass.Pulse (Word)
open Square (machine)

private theorem hop (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i=(frame x t i ^^ (frame x t (i+1) || frame x t (i+2))) := by
  rw [Ruler.add,frame,run,run,Rule30.step,Int.natCast_one,Int.add_sub_cancel,
    show i+1+1=i+2 by omega]
  rfl

def gate (b : Bool) (z : Row) := (z 2 != z 3) && ((z 1 ^^ z 3)==b)
def stepGate (b p q r : Bool) := (q != r) && ((p ^^ r)==b)

theorem preserved (b p q r : Bool) :
    stepGate b (p ^^ (q || r)) (!q) (!r)=stepGate b p q r := by
  revert b p q r
  decide

variable (n : Nat) (x y : Bool)

theorem fourth (t : Nat) : frame (row n x y) t 4=true := by
  have h : frame (row n x y) (1*t) 4=row n x y 4 :=
    (clock n x y).fixed t 4 (Int.le_refl _)
  rw [Nat.one_mul] at h
  exact h.trans ((top n x y 3).trans (by cases x <;> cases y <;> decide))

theorem shielding (b : Bool) (t : Nat) :
    gate b (frame (row n x y) t)=true ↔ x≠y ∧ y=b := by
  induction t with
  | zero =>
    have g : row n x y 1=false :=
      (top n x y 0).trans (by cases x <;> cases y <;> decide)
    rw [Ruler.origin,gate,g,(literal n x y).1,(literal n x y).2.1]
    cases x <;> cases y <;> cases b <;> decide
  | succ t ih =>
    rw [←ih]
    change stepGate b (frame _ (t+1) 1) (frame _ (t+1) 2) (frame _ (t+1) 3)=true ↔ _
    rw [hop,hop,hop,show (1:Int)+1=2 from rfl,show (1:Int)+2=3 from rfl,
      show (2:Int)+1=3 from rfl,show (2:Int)+2=4 from rfl,show (3:Int)+1=4 from rfl,
      fourth,Bool.or_true,Bool.true_or,Bool.xor_true,Bool.xor_true,preserved]
    rfl

theorem current (i : Nat) (l : i≤index n 2) :
    let c := clock n x y
    let t := strobe n x y i
    let s := state n x y i
    ∀j v,Binary.parse c 3 (frame c.x t) j v=true ↔ i=j ∧ v=s.tape := by
  let c := clock n x y
  have a : Flare.Focus.Path.live machine (tape n x y) i :=
    fun j h => before n x y _ (by omega)
  obtain ⟨_,e,u⟩ := Binary.reaches (c:=c) rfl a
  change (state n x y i).tape.length≤Binary.capacity c 3 i at u
  have g : frame c.x (strobe n x y i)=c.row (strobe n x y i) := by
    rw [Fast.Clock.row,show c.P=1 from rfl,Nat.one_mul]
  dsimp only
  rw [g]
  exact Binary.parsed c e u

theorem bound (d : Nat) : (tape n x y).length<index n d := by
  have := long n x y
  unfold index;omega

theorem when (q : x≠y) (d : Nat) (l : d≤2) :
    Reach.instant (clock n x y) (tape n x y) (word d) (index n d)=tick n x y d := by
  rw [Reach.instant,show (clock n x y).P=1 from rfl,Nat.one_mul,←terminal n x y q d l]
  rfl

theorem actual (q : x≠y) (d : Nat) (l : d≤2) :
    let c := clock n x y
    ∀j v,Binary.parse c 3 (frame c.x (tick n x y d)) j v=true ↔
      index n d=j ∧ v=word d := by
  have z := current n x y (index n d) (by unfold index;omega)
  dsimp only at z
  rwa [terminal _ _ _ q _ l] at z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
