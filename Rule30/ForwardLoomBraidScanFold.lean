import Rule30.ForwardLoomBraidScanPatch

/-! One complete two-sided Rule 110 generation. The only input
transformation here is copying and rearranging source bits. On an
infinite stream the useful outputs occur once every 45 raw ticks,
alternately for sites 0, -1, 1, -2, 2, ... . There is no second sweep. -/
namespace Rule30.ForwardLoom.Braid.Scan.Fold

/-- Number the source sites from the middle out. -/
def slot (j : Int) : Nat :=
  if j<0 then (-2*j-1).toNat else (2*j).toNat

def center (s : Nat) : Int :=
  if s%2=0 then ↑(s/2:Nat) else -↑(s/2:Nat)-1

theorem center_slot (j : Int) : center (slot j)=j := by
  unfold center slot
  split <;> split <;> omega

theorem slot_center (s : Nat) : slot (center s)=s := by
  unfold slot center
  split <;> split <;> omega

def address (k : Nat) := center (k/3) - 1 + ↑(k%3)
def input (v : Row) (k : Nat) := v (address k)
def seed (v e : Row) := board (input v) e

theorem triple (s : Nat) (i : Nat) (a : i<3) :
    address (3*s+i)=center s-1+↑i := by
  rw [address, show (3*s+i)/3=s by omega,show (3*s+i)%3=i by omega]

theorem window (v : Row) (s : Nat) :
    rule110 (input v (3*s)) (input v (3*s+1)) (input v (3*s+2)) =
      step110 v (center s) := by
  have a := triple s 0 (by decide)
  simp only [Nat.add_zero,Int.natCast_zero,Int.add_zero] at a
  rw [input,input,input,a,triple s 1 (by decide),triple s 2 (by decide),
    show center s-1+↑(1:Nat)=center s by omega,
    show center s-1+↑(2:Nat)=center s+1 by omega,step110]

/-- Every third answer is a desired output. No timing or position
depends on the data. -/
theorem serial (v e : Row) (s : Nat) :
    run (seed v e) (45*s+11) (-27*↑s-1) = step110 v (center s) := by
  rw [seed, show 45*s+11=15*(3*s)+11 by omega,
    show -27*↑s-1=site (3*s)-1 by unfold site;omega,fullRow,window]

/-- One autonomous orbit for the entire updated row indexed by ℤ. -/
theorem whole (v e : Row) (j : Int) :
    run (seed v e) (45*slot j+11) (-27*↑(slot j)-1) = step110 v j := by
  rw [serial,center_slot]

theorem east (v e : Row) (j : Int) (h : 7 ≤ j) : seed v e j = e j :=
  exterior _ _ _ h

/-- Finite installations handle the entire interval [-n,n) on one row.
As for the forward scan, both exterior half-lines are arbitrary. -/
theorem finite {x v : Row} {n : Nat} (h : Contains x (input v) (6*n))
    (j : Int) (l : -↑n ≤ j) (r : j < ↑n) :
    run x (45*slot j+11) (-27*↑(slot j)-1) = step110 v j := by
  have z : 3*slot j<6*n := by unfold slot;split <;> omega
  rw [show 45*slot j+11=15*(3*slot j)+11 by omega,
    show -27*↑(slot j)-1=site (3*slot j)-1 by unfold site;omega,
    embedded h z,window,center_slot]

end Rule30.ForwardLoom.Braid.Scan.Fold
