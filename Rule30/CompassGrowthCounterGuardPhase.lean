import Rule30.CompassGrowthCounterTimerProgram

/-!
Universal calibration on the single-marker orbit. The phase for
a chosen height makes every pivot dark at its own stationary
arrival. One tick before the full dyadic reset there is also a
contiguous all-one suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
open Scale.Fresh (single)
open Ruler (frame add front)
open Rule30.Counter (one)

def depth (j : Nat) := single.train.distance j

theorem order {i j : Nat} (h : i<j) : depth i<depth j := single.train.increasing h

theorem bounds (i : Nat) : i<depth i ∧ depth i<2*2^i := by
  have h := single.train.bounds i
  have e : single.train.spacing i=2^i := by change 2^(-(0:Int)).toNat*2^i=_;simp
  rw [e] at h
  exact h

theorem toggle (t j : Nat) :
    Rightmost (Fast.origin (2^j+t)) (Fast.origin t) (-↑(depth j)) := by
  have a := front (Fast.mark single.train j) t
  have e : single.train.spacing j=2^j := by change 2^(-(0:Int)).toNat*2^j=_;simp
  have d : single.train.ray j= -↑(depth j) := by
    change (0:Int)-↑(depth j)=_
    omega
  rw [e,d,←add] at a
  exact a

def cell (t j : Nat) := Fast.origin (t+depth j) (-↑(depth j))

def phase : Nat → Nat
  | 0 => 0
  | n+1 => let a := phase n
           if cell a n then 2^n+a else a

theorem change (t i : Nat) : cell (2^i+t) i≠cell t i := by
  unfold cell
  rw [Nat.add_assoc]
  exact (toggle _ _).1

theorem same (t : Nat) {i j : Nat} (h : i<j) : cell (2^j+t) i=cell t i := by
  unfold cell
  rw [Nat.add_assoc]
  exact (toggle _ j).2 _ (by have := order h;omega)

theorem dark {i n : Nat} (l : i<n) : cell (phase n) i=false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [phase]
    by_cases h : i=n
    · subst i
      split
      · rename_i y
        exact Bool.eq_false_iff.mpr (fun e => change _ _ (e.trans y.symm))
      exact Bool.eq_false_iff.mpr (by assumption)
    split
    · rw [same _ (by omega : i<n)]
      exact ih (by omega)
    exact ih (by omega)

theorem reset {j : Nat} {i : Int} (d : -↑(depth j)<i) (f : i<0) :
    Fast.origin (2^j) i=false := by
  have h := (toggle 0 j).2 i d
  rw [Nat.add_zero,Fast.origin,Fast.origin,Ruler.origin] at h
  exact h.trans (single.edge.2 _ f)

theorem white (j : Nat) {i : Int} (d : -↑(depth j)<i) (f : i≤0) :
    Fast.origin (2^j-1) i=true := by
  suffices ∀ n : Nat, n<depth j → Fast.origin (2^j-1) (-↑n)=true by
    simpa only [show -↑(-i).toNat=i by omega] using this (-i).toNat (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Int.natCast_zero,Int.neg_zero]
    exact (Clock.one.after _).1
  | succ n ih =>
    intro l
    have v := reset (j:=j) (i:=-↑(n+1:Nat)) (by omega) (by omega)
    rw [Fast.origin,show 2^j=2^j-1+1 by have := Nat.two_pow_pos j;omega,
      Pulse.update,show -↑(n+1:Nat)+1= -(n:Int) by omega] at v
    change (Fast.origin _ _ ^^ (Fast.origin _ _ || Fast.origin _ _))=_ at v
    rw [ih (by omega)] at v
    simpa using v

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
