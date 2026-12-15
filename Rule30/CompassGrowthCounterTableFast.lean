import Rule30.CompassGrowthCounterTableSparse

/-!
Successive absolute dates on one marker orbit. A small offset serves
as a reference launch for each instruction. The offset is chosen so
that the new date is strictly later than the measured current date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
open Ruler (frame add)
open Scale.Fresh (Ready single)
open Rule30.Counter (one)

variable {k : Nat} (p : Program k)

/-- Doubling the offset gives the width of the calibration seed. -/
def offset (k w m : Nat) := (w.log2/4+1-level k m)/2

def origin (a : Nat) := frame one a

theorem fresh (a : Nat) : Ready (origin a) (-↑(2*a:Nat)) := by
  have h := single.after a
  rw [show (0:Int)-2*↑a= -↑(2*a:Nat) by omega] at h
  exact h

def reference (w : Nat) (c : State k) :=
  let a := offset k w (total c)
  launch p (origin a) (2*a) c

def date (w : Nat) (c : State k) :=
  let a := offset k w (total c)
  a+waitFor p (origin a) (2*a) c

theorem placed_at (w : Nat) (c : State k) :
    Holds p c (reference p w c) :=
  placed p (fresh _) c

theorem physical (w : Nat) (c : State k) :
    (reference p w c).data=origin (date p w c) := by
  rw [date,origin,add]
  rfl

theorem measured_at (w : Nat) (c : State k) :
    (reference p w c).width=(reference p w c).bound ∧
    (reference p w c).bound=2*date p w c := by
  refine ⟨measured (ready p (fresh _) c) (Nat.le_refl _),?_⟩
  unfold reference date launch
  dsimp only
  omega

theorem after (w : Nat) (c : State k) : w<2*date p w c := by
  let a := offset k w (total c)
  let i := 2*a+level k (total c)+1
  let b := radix k (2*a) (total c)
  let d := distance (origin a) (2*a) k (total c)
  let u := pack b c.pc.val (total c) d
  have l : w<2^(i*4) := by
    by_cases e : w=0
    · rw [e];exact Nat.two_pow_pos _
    apply (Nat.log2_lt e).mp
    unfold i a offset
    omega
  have r : b=2^i := by rw [show i=2*a+level k (total c)+1 from rfl,Nat.pow_succ,Nat.mul_comm];rfl
  have y : c.pc.val≤k := Nat.le_of_lt_succ c.pc.isLt
  have z : i<b := by rw [r];exact Nat.lt_two_pow_self
  have j : total c≤i := by unfold i level;omega
  have fit : k<b := by
    have := payload_fit k (2*a) (total c)
    unfold b radix
    omega
  have v : d<b := (enough (fresh a) k _).2.1
  have g : b^3≤u := (pack_size (show c.pc.val<b by omega) (show total c<b by omega) v).1
  have m := Nat.mul_le_mul_left b g
  rw [Nat.pow_mul,←r,Nat.pow_succ b 3,Nat.mul_comm (b^3)] at l
  change w<2*(a+(b*u+(finish d-amount p c)))
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
