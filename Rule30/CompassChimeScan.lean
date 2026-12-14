import Rule30.CompassChimeSync

/-!
Find the address by following the two-cell moving head. At elapsed
tick t only the first 2t+1 probe positions have been observed.
The stopping address is available well before the tests of either
candidate return.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime.Panel
open Gray (index)
open HeadContact (probe Stops Train)
open Ruler (frame)

variable (q : Panel)

def scan (x : Row) (t : Nat) :=
  Odometer.first (fun i => probe x q.source (i+1)) (2*t)+1
def seen (x : Row) (t : Nat) := probe x q.source (q.scan x t)
def lookup (d : Nat) :=
  Odometer.first (fun j => decide (q.distance j=d)) (d+2)

theorem early {n j : Nat} (h : j=index n) :
    ∀ i>q.tap (j+1), q.row n i=q.entry n i := by
  obtain ⟨a,u⟩ := residue h
  obtain ⟨b,v⟩ := difference h
  rw [row,u,Turn.Panel.entry,v,wait,Turn.unit,
    show 2^(j+4)=2^(j+1)*8 from Nat.pow_add 2 (j+1) 3,
    show 2^(j+3)=2^(j+1)*4 from Nat.pow_add 2 (j+1) 2,
    Nat.mul_assoc (2^(j+1)) 8,Nat.mul_assoc (2^(j+1)) 4]
  intro i hi
  rw [q.periodic _ _ _ i hi,q.periodic _ _ _ i hi,q.periodic _ _ _ i hi]

theorem stop {n j : Nat} (h : j=index n) :
    Stops (q.row n) q.source (q.distance j) := by
  have p := q.early h
  have u := q.decreasing (show j<j+1 by omega)
  have v := q.contact (Nat.le_of_eq h) (q.row n) (fun i hi => p i (by omega))
  exact v.2.2.1.mpr ((p _ u).trans (q.launch h).1)

theorem read (j : Nat) : q.lookup (q.distance j)=j := by
  have p := (q.e.bounds (q.i+j)).1
  apply Tally.found (by unfold Tally.Board.distance;omega) (by simp)
  intro k hk
  have a := q.e.increasing (show q.i+k<q.i+j by omega)
  have b := (q.geometry k).1
  unfold Tally.Board.distance at *
  exact decide_eq_false (by omega)

theorem bounded (x : Row) (t : Nat) : q.scan x t/2≤t := by
  have u := (Odometer.first_spec (fun i => probe x q.source (i+1)) (2*t)).1
  unfold scan
  omega

theorem arrived {n j : Nat} (h : j=index n) {t : Nat} (p : q.distance j/2≤t) :
    q.scan (q.row n) t=q.distance j ∧ q.seen (q.row n) t=true ∧
      q.lookup (q.scan (q.row n) t)=j := by
  have u := (q.geometry j).1
  have v := q.stop h
  have r : q.scan (q.row n) t=q.distance j := by
    have a : q.distance j-1+1=q.distance j := by omega
    rw [scan,Tally.found (show q.distance j-1≤2*t by omega) (by rw [a];exact v.2)
      (fun i hi => v.1 (i+1) (by omega) (by omega)),a]
  rw [seen,r,q.read]
  exact ⟨rfl,v.2,rfl⟩

theorem waiting {n j : Nat} (h : j=index n) {t : Nat} (p : t<q.distance j/2) :
    q.seen (q.row n) t=false := by
  have a := q.bounded (q.row n) t
  exact (q.stop h).1 (q.scan (q.row n) t) (Nat.succ_pos _) (by omega)

theorem promptly (j : Nat) : q.distance j/2<q.P*2^j := by
  have a := (q.e.timely (q.i+j)).2.2
  rw [Train.spacing,Nat.pow_add,←Nat.mul_assoc] at a
  unfold Tally.Board.distance Tally.Board.P Train.spacing
  omega

end Rule30.Rotor.Front.Pair.Compass.Chime.Panel
