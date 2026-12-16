import Rule30.PentaVeilRun
import Rule30.FlareInverterWest

/-! Generated Veil heads have already appeared once on the same
ray. Opposite outcomes at a common appointment cannot have equal
strict ray histories. This rules out a sufficient condition for
sharing Pin plates, not every possible common installation. -/
namespace Rule30.Penta.Veil.Past
open Rotor.Front.Pair.Compass.Queue (Panel)
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
variable (q : Panel) (s k r : Nat)

def time (q : Panel) (r : Nat) := q.P*r
def pos (q : Panel) (k r : Nat) := q.tap (rank k)+↑(time q r)

def contact := run (q.stream s) (time q r) (pos q k r)

theorem size (m k : Nat) (M : Key) (d : Bool) (w : List Bool) (l : m≤k) :
    period k≤readAt (face m k M (d::w)) := by
  have d' : 4≤digit (m-k) (drop M k) d := by
    rw [digit,Nat.sub_eq_zero_of_le l,if_pos rfl]
    split <;> omega
  have z : 4≤face m k M (d::w)/8^k := by
    rw [uncover,paint];omega
  have v := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<8))).mp z
  exact Nat.le_trans v (Nat.le_add_right ..)

theorem same (i : Int) (h : q.tap (rank k)≤i) :
    run (q.stream s) (time q (r+period k)) (i+↑(time q (r+period k)))=
      run (q.stream s) (time q r) (i+↑(time q r)) := by
  change q.after (q.stream s) (r+period k) i=q.after (q.stream s) r i
  rw [q.clock,q.clock,←Nat.add_assoc]
  have g : period k=2^(rank k+1)*1 := by
    rw [period,Nat.pow_succ,scale];omega
  rw [g]
  exact q.periodic _ _ _ _ (Int.lt_of_lt_of_le (q.decreasing (Nat.lt_succ_self _)) h)

theorem opposite :
    contact q s k (r+2*8^k)=(!contact q s k r) := by
  change q.after (q.stream s) (r+2*8^k) (q.tap (rank k))=
    (!q.after (q.stream s) r (q.tap (rank k)))
  rw [q.clock,q.clock,←Nat.add_assoc,←scale,←Nat.mul_one (2^(rank k)),q.stride]
  simp

theorem sooner (l : period k≤r) : time q (r-period k)<time q r :=
  Nat.mul_lt_mul_of_pos_left (by have := large k;omega) (q.e.positive _)

theorem previous (l : period k≤r) : contact q s k (r-period k)=contact q s k r := by
  have g := same q s k (r-period k) _ (Int.le_refl _)
  rw [Nat.sub_add_cancel l] at g
  exact g.symm

theorem distinct {s' : Nat} (l : period k≤r)
    (h : contact q s k r≠contact q s' k r) :
    Pin.past (q.stream s) (time q r) (pos q k r)≠
      Pin.past (q.stream s') (time q r) (pos q k r) := by
  intro e
  apply h
  rw [←previous q s k r l,←previous q s' k r l]
  have g := congrArg Prod.fst (congrFun e ⟨time q (r-period k),sooner q k r l⟩)
  simp only [Pin.past,Beam.past,pos,Int.add_sub_cancel] at g
  exact g

end Rule30.Penta.Veil.Past
