import Rule30.CompassStockPulse

/-!
A remote Toffoli on three literal independent cells.

Only sites 0, 1 and `distance r` carry the gate inputs. The space
between them and the right exterior are the same period-101 row.
All moving rays from `-4*r` through `-1` return simultaneously,
irrespective of their initial contents or anything farther left.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon
open Ruler

def delay (r : Nat) := 101*2^(4*r+1)
def waves (r : Nat) := delay r / 10
def distance (r : Nat) := reach (waves r)

theorem delay.succ (r : Nat) : delay (r+1)=delay r*16 := by
  rw [delay,show 4*(r+1)+1=4*r+1+4 by omega,Nat.pow_add,← Nat.mul_assoc]
  rfl

theorem delay.eq (r : Nat) : delay r=1+10*waves r+1 := by
  have e : delay r%10=2 := by
    induction r with
    | zero => decide
    | succ r ih => rw [succ];omega
  unfold waves
  omega

def Mounted (x : Row) (r : Nat) :=
  ∀ j≥2, j≠distance r → x j=bed 0 j

def mount (r : Nat) (b : Bool) (low : Row) : Row := fun j =>
  if j<2 then low j else single (waves r) b j

variable {x : Row} {r : Nat}

theorem mount.ok (r : Nat) (b : Bool) (low : Row) : Mounted (mount r b low) r := by
  intro j hj ne
  unfold distance at ne
  rw [mount,if_neg (by omega),single,if_neg ne]

theorem mount.local (r : Nat) (b : Bool) (low : Row) (j : Int) (h : j≤1) :
    mount r b low j=low j := if_pos (by omega)

theorem distance.far (r : Nat) : 4≤distance r := by unfold distance reach;omega

theorem mount.remote (r : Nat) (b : Bool) (low : Row) : mount r b low (distance r)=b := by
  rw [mount,if_neg (by have := distance.far r;omega),single,distance,if_pos rfl]

/-- An actual Toffoli with remote and adjacent inputs retained and
an arbitrary finite block of raw memory restored. -/
theorem Mounted.toffoli (h : Mounted x r) :
    Outcome x (delay r) (4*r) (x (distance r)) ∧
    ∀ j≥distance r, frame x (delay r) j=x j := by
  have sync : (delay r)%101=0 := by unfold delay;omega
  have dy := delay.eq r
  constructor
  · rw [dy]
    refine (single.signal (k:=waves r) (by omega) (x (distance r))).fire ?_ (by omega) (m:=1) ?_
    · intro j lo
      by_cases e : j=distance r
      · rw [e,single,distance,if_pos rfl]
      rw [h j lo e,single];exact (if_neg e).symm
    rw [←dy,delay,Nat.mul_one]
  have after (i : Int) (lt : distance r<i) : x i=bed 0 i :=
    h i (by have := distance.far r;omega) (by omega)
  have period (i : Int) : bed (delay r) i=bed 0 i := by apply bit.same;omega
  intro j hj
  by_cases e : j=distance r
  · subst j
    have a := Pulse.unique after (delay r)
    rw [bed.row,period,Bool.xor_left_inj] at a
    exact a
  rw [same (x:=x) (y:=bed 0) (a:=j) (fun i hi => after i (by omega)) (delay r) j (by omega),
    bed.row,period,after _ (by omega)]

example : delay 0=202 ∧ distance 0=184 ∧ delay 1=3232 ∧ distance 1=2911 := by decide

end Rule30.Rotor.Front.Pair.Compass.Ribbon
