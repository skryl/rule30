import Rule30.CompassBellApertureSevenSoundCensusTime

/-! The selector is absent from the timetable. The two possible
selector mismatches have fixed offsets of different dyadic orders.
All positive and negative candidates are on one shared clock. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag (Bits)
open Rotor.Front.Pair.Compass.Queue (formula limit)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concat, launch → ignite

def entry (v : Bits) (b : Bool) := ignite 0 (raw v b)
def target (n : Nat) := 2^(3*index n)
def site (n : Nat) := 3*index n+2
def wait (v : Bits) := target v.length-entry v (parity v)
def level (r : Bool) := if r then 34 else 10
def low (r : Bool) := 2^level r
def high (n : Nat) := 2^(3*(8*(2+n))+13)
def missDate (n : Nat) (r : Bool) :=
  if r then target n+low r-high n else target n+high n-low r

variable (v : Bits) (b : Bool)

private theorem lead :
    digit (requests (side v false))=digit (requests (side v true))+low (parity v) := by
  rw [side,side,prelude,prelude]
  cases parity v
  · change digit ((aux++Z)++requests v)=digit ((Z++Z)++requests v)+low false
    rw [concat,concat (Z++Z),show (aux++Z).length=16 from rfl,show (Z++Z).length=16 from rfl,
      Nat.add_right_comm _ _ (low false)]
    rfl
  change digit ((Z++aux)++requests v)=digit ((Z++Z)++requests v)+low true
  rw [concat,concat (Z++Z),show (Z++aux).length=16 from rfl,show (Z++Z).length=16 from rfl,
    Nat.add_right_comm _ _ (low true)]
  rfl

private theorem trail (x : Bits) :
    digit (slot true++x)=digit (slot false++x)+2^13 := by
  rw [concat,concat,show (slot true).length=8 from rfl,show (slot false).length=8 from rfl,
    Nat.add_right_comm _ _ (2^13)]
  rfl

theorem relation :
    entry v false+high v.length=entry v true+low (parity v) := by
  let y := slots (v++[true])++(quiet++D)
  have form (c : Bool) :
      entry v c=digit (requests (side v c))+2^(3*(8*(2+v.length)))*digit (slot c++y)+1 := by
    rw [entry,formula,Nat.pow_zero,Nat.one_mul,raw,concat,(widthAt _).2,sideLength]
    change _+_*digit ((slot c++slots (v++[true]))++(quiet++D))+1=_
    rw [List.append_assoc]
  rw [form,form,lead,trail,Nat.mul_add (2^_) _ (2^13),high,Nat.pow_add 2 _ 13]
  omega

theorem room : entry v b<target v.length := by
  have g := (Rotor.Front.Pair.Compass.Queue.range 0 (raw v b)).2
  rw [limit,Nat.zero_add,full] at g
  exact Nat.lt_of_le_of_lt g ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by unfold index;omega))

theorem appointed : entry v (parity v)+wait v=target v.length :=
  Nat.add_sub_of_le (Nat.le_of_lt (room v _))

theorem arrival :
    entry v (!parity v)+wait v=missDate v.length (parity v) := by
  have h := relation v
  have g := appointed v
  rw [missDate]
  cases e : parity v <;> rw [e] at h g <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,
    if_false] at * <;> omega

theorem ahead : 0<wait v := Nat.sub_pos_of_lt (room v _)

end Rule30.Watched.Control.Seven.Edge.Sound.Census
